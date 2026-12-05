module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.PigeonPPPBasic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Application to `PPP` (`Pigeon`) and Appendix A Combinatorial Estimates

This module completes Section 4.1 (`arxiv_1.tex:399-500`) and Appendix A
(`arxiv_1.tex:854-877`) of `arXiv:2606.04697`:

* `pigeon_stratum_card` and `pigeon_appendix_a_step`: exact Appendix A counts
  `a_l = C(r, l) * C(n - r, k - (r - l)) * (n - 1 - r)_{k - (r - l)}` and uniform ratio bound
  `a_{l+1} * (n - s - r + 1) ≤ a_l * (r * s²)`.
* `pigeon_tiling_bound`, `pigeon_reducible_restrict`, and `pigeon_ratio_tendsto_zero`:
  verification of Conditions (2b) and (2d) of Theorem 1 for `Pigeon`.
* `pigeon_no_randReducible_of_no_reducible` and `pigeon_reducible_iff_randReducible`:
  equivalence of deterministic and randomized reducibility from `Pigeon` to any `S ∈ TFNP`.
-/

public section

namespace Papers.arxiv_2606_04697

open Filter

/-! ### Appendix A: Exact Stratum Counts and Ratio Estimate -/

/-- Appendix A (`arxiv_1.tex:863-866`): for any `τ ∈ pigeonP n r` (`1 ≤ n`, `l ≤ r`, `r ≤ k`),
the number of `κ ∈ pigeonP n k` consistent with `τ` on `pigeonHard n` sharing exactly `r - l`
non-`*` positions with `τ` equals
`C(r, l) * C(n - r, k - (r - l)) * (n - 1 - r).descFactorial (k - (r - l))`. -/
theorem pigeon_stratum_card {n r k l : ℕ} (hn : 1 ≤ n) (hl : l ≤ r) (hrk : r ≤ k)
    {τ : (pigeonInst n).PA} (hτ : τ ∈ pigeonP n r) :
    (cfilter (pigeonP n k) fun κ ↦
        PartialAssignment.ConsistentOn (pigeonHard n) κ τ ∧
          (κ.support ∩ τ.support).card = r - l).card =
      r.choose l * (n - r).choose (k - (r - l)) * (n - 1 - r).descFactorial (k - (r - l)) := by
  classical
  rw [cfilter_eq_filter]
  have hτp : IsPigeonPartialInj n τ := (mem_pigeonP_iff.mp hτ).1
  have hτsz : τ.support.card = r := by
    rw [← PartialAssignment.size_eq_card_support]
    exact (mem_pigeonP_iff.mp hτ).2
  have hτimg : (pigeonHoleImg τ).card = r := by
    rw [card_pigeonHoleImg_eq_size hτp, PartialAssignment.size_eq_card_support, hτsz]
  let m := k - (r - l)
  let TSet := { C : Finset (Fin n) // C ∈ τ.support.powersetCard (r - l) }
  let DSet := { D : Finset (Fin n) // D ∈ (Finset.univ \ τ.support).powersetCard m }
  let HRest := { h : Fin (n - 1) // h ∉ pigeonHoleImg τ }
  let Stratum := (pigeonP n k).filter fun κ ↦
    PartialAssignment.ConsistentOn (pigeonHard n) κ τ ∧ (κ.support ∩ τ.support).card = r - l
  let toTuple (κ : Stratum) : Σ CD : TSet × DSet, (CD.2.val ↪ HRest) := by
    have hmem := Finset.mem_filter.mp κ.property
    have hκp : IsPigeonPartialInj n κ.val := (mem_pigeonP_iff.mp hmem.1).1
    have hκsz : κ.val.support.card = k := by
      rw [← PartialAssignment.size_eq_card_support]
      exact (mem_pigeonP_iff.mp hmem.1).2
    have hcons := (pigeon_consistentOn_iff_disjoint_images hn hκp hτp).mp hmem.2.1
    let C : TSet := ⟨κ.val.support ∩ τ.support,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hmem.2.2⟩⟩
    have hDsub : κ.val.support \ τ.support ⊆ Finset.univ \ τ.support :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hDcard : (κ.val.support \ τ.support).card = m := by
      have h1 := Finset.card_sdiff_add_card_inter κ.val.support τ.support
      omega
    let D : DSet := ⟨κ.val.support \ τ.support, Finset.mem_powersetCard.mpr ⟨hDsub, hDcard⟩⟩
    let f : D.val ↪ HRest :=
      { toFun := fun i ↦
          have hiκ : i.val ∈ κ.val.support := (Finset.mem_sdiff.mp i.property).1
          ⟨pigeonHoleOf hκp i.val hiκ, by
            intro hmemImg
            obtain ⟨j, hj⟩ := mem_pigeonHoleImg_iff.mp hmemImg
            have hij : i.val = j := hcons.2 i.val j _ (pigeonHoleOf_eq hκp hiκ) hj
            have hiτ : i.val ∈ τ.support :=
              PartialAssignment.mem_support_iff.mpr (by rw [hij, hj]; simp)
            exact (Finset.mem_sdiff.mp i.property).2 hiτ⟩
        inj' := fun i₁ i₂ heq ↦ by
          apply Subtype.ext
          have hi₁ : i₁.val ∈ κ.val.support := (Finset.mem_sdiff.mp i₁.property).1
          have hi₂ : i₂.val ∈ κ.val.support := (Finset.mem_sdiff.mp i₂.property).1
          have hEq : pigeonHoleOf hκp i₁.val hi₁ = pigeonHoleOf hκp i₂.val hi₂ :=
            congrArg Subtype.val heq
          exact hκp.2 i₁.val i₂.val (pigeonHoleOf hκp i₁.val hi₁)
            (pigeonHoleOf_eq hκp hi₁) (hEq ▸ pigeonHoleOf_eq hκp hi₂) }
    exact ⟨(C, D), f⟩
  let ofTuple (t : Σ CD : TSet × DSet, (CD.2.val ↪ HRest)) : Stratum := by
    rcases t with ⟨⟨C, D⟩, f⟩
    have hCmem := Finset.mem_powersetCard.mp C.property
    have hDmem := Finset.mem_powersetCard.mp D.property
    have hdisjDT : Disjoint D.val τ.support :=
      Finset.disjoint_sdiff.symm.mono_left hDmem.1
    have hdisjCD : Disjoint C.val D.val := hdisjDT.symm.mono_left hCmem.1
    let κ : (pigeonInst n).PA := fun i ↦
      if i ∈ C.val then τ i
      else if hi : i ∈ D.val then some (some (f ⟨i, hi⟩).val)
      else none
    have hκ_supp : κ.support = C.val ∪ D.val := by
      ext i
      simp only [PartialAssignment.mem_support_iff, Finset.mem_union]
      by_cases hiC : i ∈ C.val
      · simp only [κ, hiC, ↓reduceIte, true_or, iff_true]
        exact PartialAssignment.mem_support_iff.mp (hCmem.1 hiC)
      · by_cases hiD : i ∈ D.val <;> simp [κ, hiC, hiD]
    have hκ_pinj : IsPigeonPartialInj n κ := by
      refine ⟨fun i hnone ↦ ?_, fun i j h hi hj ↦ ?_⟩
      · by_cases hiC : i ∈ C.val
        · simp only [κ, hiC, ↓reduceIte] at hnone
          exact hτp.1 i hnone
        · by_cases hiD : i ∈ D.val <;> simp [κ, hiC, hiD] at hnone
      · by_cases hiC : i ∈ C.val <;> by_cases hjC : j ∈ C.val
        · simp only [κ, hiC, hjC, ↓reduceIte] at hi hj
          exact hτp.2 i j h hi hj
        · simp only [κ, hiC, hjC, ↓reduceIte] at hi hj
          by_cases hjD : j ∈ D.val
          · simp only [hjD, ↓reduceDIte, Option.some.injEq] at hj
            exact False.elim ((f ⟨j, hjD⟩).property (hj ▸ mem_pigeonHoleImg_iff.mpr ⟨i, hi⟩))
          · simp [hjD] at hj
        · simp only [κ, hiC, hjC, ↓reduceIte] at hi hj
          by_cases hiD : i ∈ D.val
          · simp only [hiD, ↓reduceDIte, Option.some.injEq] at hi
            exact False.elim ((f ⟨i, hiD⟩).property (hi ▸ mem_pigeonHoleImg_iff.mpr ⟨j, hj⟩))
          · simp [hiD] at hi
        · simp only [κ, hiC, hjC, ↓reduceIte] at hi hj
          by_cases hiD : i ∈ D.val <;> by_cases hjD : j ∈ D.val
          · simp only [hiD, hjD, ↓reduceDIte, Option.some.injEq] at hi hj
            exact congrArg Subtype.val (f.injective (Subtype.ext (hi.trans hj.symm)))
          · simp [hjD] at hj
          · simp [hiD] at hi
          · simp [hiD] at hi
    have hκ_mem : κ ∈ pigeonP n k := by
      rw [mem_pigeonP_iff]
      refine ⟨hκ_pinj, ?_⟩
      rw [PartialAssignment.size_eq_card_support, hκ_supp,
        Finset.card_union_of_disjoint hdisjCD, hCmem.2, hDmem.2]
      omega
    have hκ_cons : PartialAssignment.ConsistentOn (pigeonHard n) κ τ := by
      rw [pigeon_consistentOn_iff_disjoint_images hn hκ_pinj hτp]
      refine ⟨fun i a b h1 h2 ↦ ?_, fun i j h h1 h2 ↦ ?_⟩
      · by_cases hiC : i ∈ C.val
        · simp only [κ, hiC, ↓reduceIte] at h1
          rw [h1] at h2
          exact Option.some.inj h2
        · by_cases hiD : i ∈ D.val
          · exfalso
            have hiT : i ∈ τ.support := PartialAssignment.mem_support_iff.mpr (by simp [h2])
            exact Finset.disjoint_left.mp hdisjDT hiD hiT
          · simp [κ, hiC, hiD] at h1
      · by_cases hiC : i ∈ C.val
        · simp only [κ, hiC, ↓reduceIte] at h1
          exact hτp.2 i j h h1 h2
        · by_cases hiD : i ∈ D.val
          · simp only [κ, hiC, hiD, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at h1
            exact False.elim ((f ⟨i, hiD⟩).property (h1 ▸ mem_pigeonHoleImg_iff.mpr ⟨j, h2⟩))
          · simp [κ, hiC, hiD] at h1
    have hκ_inter : κ.support ∩ τ.support = C.val := by
      rw [hκ_supp, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hCmem.1,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjDT, Finset.union_empty]
    exact ⟨κ, Finset.mem_filter.mpr ⟨hκ_mem, hκ_cons, by rw [hκ_inter, hCmem.2]⟩⟩
  have hbij : Fintype.card Stratum =
      Fintype.card (Σ CD : TSet × DSet, (CD.2.val ↪ HRest)) := by
    refine Fintype.card_congr
      { toFun := toTuple
        invFun := ofTuple
        left_inv := fun κ ↦ by
          apply Subtype.ext
          funext i
          have hmem := Finset.mem_filter.mp κ.property
          have hκp : IsPigeonPartialInj n κ.val := (mem_pigeonP_iff.mp hmem.1).1
          have hcons := (pigeon_consistentOn_iff_disjoint_images hn hκp hτp).mp hmem.2.1
          dsimp only [toTuple, ofTuple]
          by_cases hiC : i ∈ κ.val.support ∩ τ.support
          · simp only [hiC, ↓reduceIte]
            have hiκ : i ∈ κ.val.support := (Finset.mem_inter.mp hiC).1
            have hiτ : i ∈ τ.support := (Finset.mem_inter.mp hiC).2
            cases hκi : κ.val i with
            | none => rw [PartialAssignment.mem_support_iff, hκi] at hiκ; simp at hiκ
            | some a =>
              cases hτi : τ i with
              | none => rw [PartialAssignment.mem_support_iff, hτi] at hiτ; simp at hiτ
              | some b => rw [hcons.1 i a b hκi hτi]
          · by_cases hiD : i ∈ κ.val.support \ τ.support
            · simp only [hiC, hiD, ↓reduceIte, ↓reduceDIte]
              have hiκ : i ∈ κ.val.support := (Finset.mem_sdiff.mp hiD).1
              exact (pigeonHoleOf_eq hκp hiκ).symm
            · simp only [hiC, hiD, ↓reduceIte, ↓reduceDIte]
              have hnotκ : i ∉ κ.val.support := fun h ↦ by
                by_cases hτi : i ∈ τ.support
                · exact hiC (Finset.mem_inter.mpr ⟨h, hτi⟩)
                · exact hiD (Finset.mem_sdiff.mpr ⟨h, hτi⟩)
              exact (Option.not_isSome_iff_eq_none.mp
                (by rwa [← PartialAssignment.mem_support_iff])).symm
        right_inv := fun t ↦ by
          rcases t with ⟨⟨C, D⟩, f⟩
          have hCmem := Finset.mem_powersetCard.mp C.property
          have hDmem := Finset.mem_powersetCard.mp D.property
          have hdisjDT : Disjoint D.val τ.support :=
            Finset.disjoint_sdiff.symm.mono_left hDmem.1
          have hκ_supp : (ofTuple ⟨(C, D), f⟩).val.support = C.val ∪ D.val := by
            ext i
            simp only [ofTuple, PartialAssignment.mem_support_iff, Finset.mem_union]
            by_cases hiC : i ∈ C.val
            · simp only [hiC, ↓reduceIte, true_or, iff_true]
              exact PartialAssignment.mem_support_iff.mp (hCmem.1 hiC)
            · by_cases hiD : i ∈ D.val <;> simp [hiC, hiD]
          have hCeq : (ofTuple ⟨(C, D), f⟩).val.support ∩ τ.support = C.val := by
            rw [hκ_supp, Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hCmem.1,
              Finset.disjoint_iff_inter_eq_empty.mp hdisjDT, Finset.union_empty]
          have hDeq : (ofTuple ⟨(C, D), f⟩).val.support \ τ.support = D.val := by
            rw [hκ_supp, Finset.union_sdiff_distrib,
              Finset.sdiff_eq_empty_iff_subset.mpr hCmem.1, Finset.empty_union,
              Finset.sdiff_eq_self_iff_disjoint.mpr hdisjDT]
          have hpair : (toTuple (ofTuple ⟨(C, D), f⟩)).1 = (C, D) :=
            Prod.ext (Subtype.ext hCeq) (Subtype.ext hDeq)
          have hEq_emb : ∀ (CD' : TSet × DSet) (f' : CD'.2.val ↪ HRest),
              CD' = (C, D) →
              (∀ i (hi : i ∈ D.val) (hi' : i ∈ CD'.2.val), (f' ⟨i, hi'⟩).val = (f ⟨i, hi⟩).val) →
              HEq f' f := by
            rintro _ f' rfl hf
            exact heq_of_eq (Function.Embedding.ext fun ⟨i, hi⟩ ↦ Subtype.ext (hf i hi hi))
          refine Sigma.ext hpair (hEq_emb _ _ hpair fun i hiD hi' ↦ ?_)
          have hinotC : i ∉ C.val := fun hiC ↦
            Finset.disjoint_left.mp hdisjDT hiD (hCmem.1 hiC)
          dsimp only [toTuple, Function.Embedding.coeFn_mk]
          have hspec := pigeonHoleOf_eq
            (mem_pigeonP_iff.mp (Finset.mem_filter.mp (ofTuple ⟨(C, D), f⟩).property).1).1
            (Finset.mem_sdiff.mp hi').1
          have hof : (ofTuple ⟨(C, D), f⟩).val i = some (some (f ⟨i, hiD⟩).val) := by
            simp [ofTuple, hinotC, hiD]
          exact Option.some.inj (Option.some.inj (hspec.symm.trans hof)) }
  rw [← Fintype.card_coe, hbij, Fintype.card_sigma]
  have hcard_HRest : Fintype.card HRest = n - 1 - r := by
    have hc : (Finset.univ \ pigeonHoleImg τ).card = n - 1 - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hτimg]
    rw [← hc, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun h ↦ by simp)
  have hterm : ∀ CD : TSet × DSet,
      Fintype.card (CD.2.val ↪ HRest) = (n - 1 - r).descFactorial m := by
    intro CD
    rw [Fintype.card_embedding_eq, hcard_HRest, Fintype.card_coe,
      (Finset.mem_powersetCard.mp CD.2.property).2]
  rw [Finset.sum_congr rfl fun CD _ ↦ hterm CD, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_prod]
  have hT : Fintype.card TSet = r.choose l := by
    rw [Fintype.card_coe, Finset.card_powersetCard, hτsz, Nat.choose_symm hl]
  have hD : Fintype.card DSet = (n - r).choose m := by
    rw [Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hτsz]
  rw [hT, hD]

/-- Exact Appendix A step ratio (`arxiv_1.tex:868-870`): for `a l = C(r, l) * C(n - r, m) *
(n - 1 - r).descFactorial m` with `m = (n - s) - (r - l)`, `l < r`, and `s + r ≤ n`,
we have `a (l + 1) * (n - s - r + 1) ≤ a l * (r * s ^ 2)`. -/
theorem pigeon_appendix_a_step {n r s l : ℕ} (hl : l < r) (hsrn : s + r ≤ n) :
    let a (j : ℕ) : ℕ :=
      r.choose j * (n - r).choose (n - s - (r - j)) *
        (n - 1 - r).descFactorial (n - s - (r - j))
    a (l + 1) * (n - s - r + 1) ≤ a l * (r * s ^ 2) := by
  intro a
  set m := n - s - (r - l)
  have hm_succ : n - s - (r - (l + 1)) = m + 1 := by omega
  have h1 : r.choose (l + 1) * (l + 1) = r.choose l * (r - l) :=
    Nat.choose_succ_right_eq r l
  have h2 : (n - r).choose (m + 1) * (m + 1) = (n - r).choose m * (n - r - m) :=
    Nat.choose_succ_right_eq (n - r) m
  have h3 : (n - 1 - r).descFactorial (m + 1) =
      (n - 1 - r - m) * (n - 1 - r).descFactorial m :=
    Nat.descFactorial_succ (n - 1 - r) m
  have hexact : a (l + 1) * ((l + 1) * (m + 1)) =
      a l * ((r - l) * (n - r - m) * (n - 1 - r - m)) := by
    simp only [a, hm_succ, h3]
    calc
      r.choose (l + 1) * (n - r).choose (m + 1) *
          ((n - 1 - r - m) * (n - 1 - r).descFactorial m) * ((l + 1) * (m + 1))
          = (r.choose (l + 1) * (l + 1)) * ((n - r).choose (m + 1) * (m + 1)) *
            ((n - 1 - r - m) * (n - 1 - r).descFactorial m) := by ring
      _ = (r.choose l * (r - l)) * ((n - r).choose m * (n - r - m)) *
            ((n - 1 - r - m) * (n - 1 - r).descFactorial m) := by rw [h1, h2]
      _ = r.choose l * (n - r).choose m * (n - 1 - r).descFactorial m *
            ((r - l) * (n - r - m) * (n - 1 - r - m)) := by ring
  have hleft : n - s - r + 1 ≤ (l + 1) * (m + 1) := by
    have h1' : n - s - r + 1 ≤ m + 1 := by omega
    have h2' : 1 ≤ l + 1 := Nat.succ_pos l
    calc
      n - s - r + 1 ≤ 1 * (m + 1) := by simpa using h1'
      _ ≤ (l + 1) * (m + 1) := Nat.mul_le_mul_right _ h2'
  have hright : (r - l) * (n - r - m) * (n - 1 - r - m) ≤ r * s ^ 2 := by
    have hr' : r - l ≤ r := Nat.sub_le r l
    have hs1 : n - r - m ≤ s := by omega
    have hs2 : n - 1 - r - m ≤ s := by omega
    calc
      (r - l) * (n - r - m) * (n - 1 - r - m) ≤ r * s * s :=
        Nat.mul_le_mul (Nat.mul_le_mul hr' hs1) hs2
      _ = r * s ^ 2 := by ring
  calc
    a (l + 1) * (n - s - r + 1) ≤ a (l + 1) * ((l + 1) * (m + 1)) :=
      Nat.mul_le_mul_left _ hleft
    _ = a l * ((r - l) * (n - r - m) * (n - 1 - r - m)) := hexact
    _ ≤ a l * (r * s ^ 2) := Nat.mul_le_mul_left _ hright

/-! ### Condition (2d) and Condition (2b) for `Pigeon` -/

/-- Condition (2d) bound for `pigeonInst n` on `pigeonHard n`, `pigeonP n r`, and
`pigeonP n (n - s)`. -/
theorem pigeon_tiling_bound {n r s : ℕ} (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrs : r + 1 ≤ s)
    (hsrn : s + r ≤ n)
    (hq1 : ((r : ℝ) * (s : ℝ) ^ 2) / ((n - s - r + 1 : ℕ) : ℝ) < 1)
    {T : Finset (pigeonInst n).PA} (hT : T ⊆ pigeonP n r) :
    (1 - ((r : ℝ) * (s : ℝ) ^ 2) / ((n - s - r + 1 : ℕ) : ℝ)) *
      ((cfilter (pigeonP n (n - s)) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (pigeonHard n) κ τ).card : ℝ) ≤
      ((cfilter (pigeonP n (n - s)) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
  classical
  set k := n - s
  set q : ℝ := ((r : ℝ) * (s : ℝ) ^ 2) / ((n - s - r + 1 : ℕ) : ℝ)
  let aNat (l : ℕ) : ℕ :=
    r.choose l * (n - r).choose (k - (r - l)) * (n - 1 - r).descFactorial (k - (r - l))
  have ha0_pos : 0 < aNat 0 := by
    have h1 : 0 < r.choose 0 := by simp
    have h2 : 0 < (n - r).choose (k - r) := Nat.choose_pos (by omega)
    have h3 : 0 < (n - 1 - r).descFactorial (k - r) :=
      Nat.descFactorial_pos.mpr (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have ha1_pos : 0 < aNat 1 := by
    have h1 : 0 < r.choose 1 := Nat.choose_pos hr1
    have h2 : 0 < (n - r).choose (k - (r - 1)) := Nat.choose_pos (by omega)
    have h3 : 0 < (n - 1 - r).descFactorial (k - (r - 1)) :=
      Nat.descFactorial_pos.mpr (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  let totalNat : ℕ := ∑ l ∈ Finset.range (r + 1), aNat l
  let γ : ℝ := (totalNat : ℝ) / (aNat 0 : ℝ)
  have hγ_gt : 1 < γ := by
    have hsum_gt : aNat 0 < totalNat := by
      have h01 : aNat 0 + aNat 1 ≤ totalNat := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp only [Finset.mem_range]
            omega
        calc
          aNat 0 + aNat 1 = ∑ l ∈ ({0, 1} : Finset ℕ), aNat l := by simp
          _ ≤ totalNat := Finset.sum_le_sum_of_subset hsub
      omega
    have ha0R : (0 : ℝ) < (aNat 0 : ℝ) := Nat.cast_pos.mpr ha0_pos
    exact (one_lt_div ha0R).mpr (Nat.cast_lt.mpr hsum_gt)
  have hγ_le : γ ≤ 1 / (1 - q) := by
    have hstep : ∀ l < r, (aNat (l + 1) : ℝ) ≤ q * (aNat l : ℝ) := by
      intro l hl
      have hnat := pigeon_appendix_a_step hl hsrn
      have hden_pos : (0 : ℝ) < ((n - s - r + 1 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.succ_pos _)
      have hR : (aNat (l + 1) : ℝ) * ((n - s - r + 1 : ℕ) : ℝ) ≤
          (aNat l : ℝ) * ((r : ℝ) * (s : ℝ) ^ 2) := by
        exact_mod_cast hnat
      rw [show q * (aNat l : ℝ) = ((aNat l : ℝ) * ((r : ℝ) * (s : ℝ) ^ 2)) /
          ((n - s - r + 1 : ℕ) : ℝ) by simp only [q]; ring]
      exact (le_div_iff₀ hden_pos).mpr hR
    have hsum_le : (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - q) := by
      rw [Nat.cast_sum]
      exact geom_ratio_sum_le (Nat.cast_nonneg _) (by positivity) hq1 hstep
    have ha0R : (0 : ℝ) < (aNat 0 : ℝ) := Nat.cast_pos.mpr ha0_pos
    rw [show γ = (totalNat : ℝ) / (aNat 0 : ℝ) from rfl, div_le_iff₀ ha0R]
    calc
      (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - q) := hsum_le
      _ = 1 / (1 - q) * (aNat 0 : ℝ) := by ring
  have htile :
      ((cfilter (pigeonP n k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (pigeonHard n) κ τ).card : ℝ) ≤
        γ * ((cfilter (pigeonP n k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
    refine tiling_optimality hγ_gt ?_ ?_ ?_ hT
    · intro τ hτ x hx hxt
      have hτp := mem_pigeonP_iff.mp hτ
      have hτsz := hτp.2
      obtain ⟨κ, hκ, hκτ, hxk⟩ :=
        pigeon_exists_refine (m := k) hx hτp.1 (by omega) (by omega) hxt
      exact ⟨κ, hκ, hκτ, hxk⟩
    · intro τ hτ
      have hτp := mem_pigeonP_iff.mp hτ
      have hτsz : τ.support.card = r := by
        rw [← PartialAssignment.size_eq_card_support]; exact hτp.2
      have hV₀_eq :
          cfilter (pigeonP n k) (fun κ ↦ PartialAssignment.ExtendsPA κ τ) =
          cfilter (pigeonP n k) (fun κ ↦
            PartialAssignment.ConsistentOn (pigeonHard n) κ τ ∧
              (κ.support ∩ τ.support).card = r - 0) := by
        ext κ
        simp only [mem_cfilter, Nat.sub_zero]
        constructor
        · rintro ⟨hκ, hext⟩
          have hκp := (mem_pigeonP_iff.mp hκ).1
          obtain ⟨x, hxHard, hxk⟩ := exists_hard_extends_of_partialInj (by omega) hκp
          refine ⟨hκ, PartialAssignment.consistentOn_iff.mpr
            ⟨x, hxHard, hxk, PartialAssignment.extends_of_extendsPA hxk hext⟩, ?_⟩
          rw [Finset.inter_eq_right.mpr (PartialAssignment.support_subset_of_extendsPA hext), hτsz]
        · rintro ⟨hκ, hcons, hcard⟩
          obtain ⟨x, _, hxk, hxt⟩ := PartialAssignment.consistentOn_iff.mp hcons
          refine ⟨hκ, PartialAssignment.extendsPA_of_extends_of_size_eq hxk hxt ?_⟩
          have heq : κ.support ∩ τ.support = τ.support :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact Finset.inter_eq_right.mp heq
      have hcard_ext :
          (cfilter (pigeonP n k) fun κ ↦ PartialAssignment.ExtendsPA κ τ).card = aNat 0 := by
        rw [hV₀_eq]
        simpa [aNat] using pigeon_stratum_card (by omega) (Nat.zero_le r) (by omega) hτ
      have hcard_cons :
          (cfilter (pigeonP n k) fun κ ↦
            PartialAssignment.ConsistentOn (pigeonHard n) κ τ).card = totalNat := by
        have hpart :
            cfilter (pigeonP n k) (fun κ ↦
              PartialAssignment.ConsistentOn (pigeonHard n) κ τ) =
            (Finset.range (r + 1)).biUnion fun l ↦
              cfilter (pigeonP n k) fun κ ↦
                PartialAssignment.ConsistentOn (pigeonHard n) κ τ ∧
                  (κ.support ∩ τ.support).card = r - l := by
          ext κ
          simp only [mem_cfilter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hκ, hcons⟩
            have hle : (κ.support ∩ τ.support).card ≤ r := by
              rw [← hτsz]; exact Finset.card_le_card Finset.inter_subset_right
            exact ⟨r - (κ.support ∩ τ.support).card, by omega, hκ, hcons, by omega⟩
          · rintro ⟨_, _, hκ, hcons, _⟩
            exact ⟨hκ, hcons⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          exact pigeon_stratum_card (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
            (by omega) hτ
        · intro l₁ hl₁ l₂ hl₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro κ h1 h2
          have h1' := (mem_cfilter.mp h1).2.2
          have h2' := (mem_cfilter.mp h2).2.2
          have hl₁' : l₁ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₁)
          have hl₂' : l₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
          omega
      have ha0R : (aNat 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha0_pos)
      rw [hcard_cons, hcard_ext]
      simp only [γ]
      field_simp [ha0R]
    · intro τ hτ
      have hτp := mem_pigeonP_iff.mp hτ
      have hτsz' : τ.size = r := hτp.2
      have hτsz : τ.support.card = r := by
        rw [← PartialAssignment.size_eq_card_support]; exact hτsz'
      let V₀ : Finset {κ // κ ∈ pigeonP n k} :=
        cfilter Finset.univ fun κ ↦ PartialAssignment.ExtendsPA κ.val τ
      let Adj : {κ // κ ∈ pigeonP n k} → {κ // κ ∈ pigeonP n k} → Prop :=
        fun κ₁ κ₂ ↦ PartialAssignment.ConsistentOn (pigeonHard n) κ₁.val κ₂.val
      let Vk : Fin r → Finset {κ // κ ∈ pigeonP n k} := fun j ↦
        cfilter Finset.univ fun κ ↦
          PartialAssignment.ConsistentOn (pigeonHard n) κ.val τ ∧
            (κ.val.support ∩ τ.support).card = r - (j.val + 1)
      have hdeg₀ : ∀ j : Fin r, ∃ d : ℕ, ∀ v ∈ V₀,
          ((Vk j).filter fun w ↦ Adj v w).card = d := by
        intro j
        refine exists_const_deg_of_transitive fun v₁ hv₁ v₂ hv₂ ↦ ?_
        have hv₁_ext : PartialAssignment.ExtendsPA v₁.val τ := (mem_cfilter.mp hv₁).2
        have hv₂_ext : PartialAssignment.ExtendsPA v₂.val τ := (mem_cfilter.mp hv₂).2
        have hv₁p : IsPigeonPartialInj n v₁.val := (mem_pigeonP_iff.mp v₁.property).1
        have hv₂p : IsPigeonPartialInj n v₂.val := (mem_pigeonP_iff.mp v₂.property).1
        obtain ⟨x₁, hx₁, hxv₁⟩ := exists_hard_extends_of_partialInj (by omega) hv₁p
        obtain ⟨x₂, hx₂, hxv₂⟩ := exists_hard_extends_of_partialInj (by omega) hv₂p
        have hc₁ : PartialAssignment.ConsistentOn (pigeonHard n) v₁.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₁, hx₁, hxv₁, PartialAssignment.extends_of_extendsPA hxv₁ hv₁_ext⟩
        have hc₂ : PartialAssignment.ConsistentOn (pigeonHard n) v₂.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₂, hx₂, hxv₂, PartialAssignment.extends_of_extendsPA hxv₂ hv₂_ext⟩
        have hl₁ : (v₁.val.support ∩ τ.support).card = r := by
          rw [Finset.inter_eq_right.mpr (PartialAssignment.support_subset_of_extendsPA hv₁_ext),
            hτsz]
        have hl₂ : (v₂.val.support ∩ τ.support).card = r := by
          rw [Finset.inter_eq_right.mpr (PartialAssignment.support_subset_of_extendsPA hv₂_ext),
            hτsz]
        obtain ⟨σ, π, hfix, hmap⟩ :=
          exists_stab_perm_pigeon (by omega) hτ v₁.property v₂.property hc₁ hc₂ hl₁ hl₂
        let e : {κ // κ ∈ pigeonP n k} ≃ {κ // κ ∈ pigeonP n k} :=
          Equiv.subtypeEquiv (pigeonActPA σ π) fun κ ↦ (pigeonActPA_mem_pigeonP_iff σ π κ).symm
        refine ⟨e, fun u w ↦ pigeonAct_consistentOn_iff σ π u.val w.val, fun w ↦ ?_,
          Subtype.ext hmap⟩
        simp only [Vk, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
        have hcons : PartialAssignment.ConsistentOn (pigeonHard n) (pigeonActPA σ π w.val) τ ↔
            PartialAssignment.ConsistentOn (pigeonHard n) w.val τ := by
          conv_lhs => rw [← hfix]
          exact pigeonAct_consistentOn_iff σ π w.val τ
        have hinter : ((pigeonActPA σ π w.val).support ∩ τ.support).card =
            (w.val.support ∩ τ.support).card := by
          have hτs : τ.support = τ.support.map σ.toEmbedding := by
            rw [← pigeonActPA_support σ π τ, hfix]
          conv_lhs =>
            rw [pigeonActPA_support σ π w.val, hτs, ← Finset.map_inter, Finset.card_map]
        rw [hcons, hinter]
      have hdeg₁ : ∀ j : Fin r, ∃ d : ℕ, 0 < d ∧ ∀ w ∈ Vk j,
          (V₀.filter fun v ↦ Adj w v).card = d := by
        intro j
        refine exists_pos_const_deg_of_transitive (fun w₁ hw₁ w₂ hw₂ ↦ ?_) (fun w hw ↦ ?_)
        · have hw₁' := (mem_cfilter.mp hw₁).2
          have hw₂' := (mem_cfilter.mp hw₂).2
          obtain ⟨σ, π, hfix, hmap⟩ := exists_stab_perm_pigeon (by omega) hτ
            w₁.property w₂.property hw₁'.1 hw₂'.1 hw₁'.2 hw₂'.2
          let e : {κ // κ ∈ pigeonP n k} ≃ {κ // κ ∈ pigeonP n k} :=
            Equiv.subtypeEquiv (pigeonActPA σ π) fun κ ↦ (pigeonActPA_mem_pigeonP_iff σ π κ).symm
          refine ⟨e, fun u v ↦ pigeonAct_consistentOn_iff σ π u.val v.val, fun v ↦ ?_,
            Subtype.ext hmap⟩
          simp only [V₀, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
          conv_lhs => rw [← hfix]
          exact pigeonAct_extendsPA_iff σ π v.val τ
        · obtain ⟨x, hxHard, hxw, hxt⟩ :=
            PartialAssignment.consistentOn_iff.mp (mem_cfilter.mp hw).2.1
          obtain ⟨v, hvP₂, hvτ, hxv⟩ :=
            pigeon_exists_refine (m := k) hxHard hτp.1 (by omega) (by omega) hxt
          exact ⟨⟨v, hvP₂⟩, mem_cfilter.mpr ⟨Finset.mem_univ _, hvτ⟩,
            PartialAssignment.consistentOn_iff.mpr ⟨x, hxHard, hxw, hxv⟩⟩
      refine ⟨r, Vk, fun j ↦ (hdeg₀ j).choose, fun j ↦ (hdeg₁ j).choose, ?_, ?_,
        fun j ↦ (hdeg₁ j).choose_spec.1,
        fun j v hv ↦ by rw [cfilter_eq_filter]; exact (hdeg₀ j).choose_spec v hv,
        fun j w hw ↦ by rw [cfilter_eq_filter]; exact (hdeg₁ j).choose_spec.2 w hw, ?_⟩
      · intro j
        rw [Finset.disjoint_left]
        intro κ h0 hj
        have hext : PartialAssignment.ExtendsPA κ.val τ := (mem_cfilter.mp h0).2
        have hcard : (κ.val.support ∩ τ.support).card = r := by
          rw [Finset.inter_eq_right.mpr (PartialAssignment.support_subset_of_extendsPA hext), hτsz]
        have hj' := (mem_cfilter.mp hj).2.2
        omega
      · intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro κ h1 h2
        have hc1 := (mem_cfilter.mp h1).2.2
        have hc2 := (mem_cfilter.mp h2).2.2
        have : j₁.val = j₂.val := by omega
        exact hne (Fin.ext this)
      · intro w ⟨v, hv, hadj⟩
        have hv_ext : PartialAssignment.ExtendsPA v.val τ := (mem_cfilter.mp hv).2
        have hw_cons : PartialAssignment.ConsistentOn (pigeonHard n) w.val τ :=
          PartialAssignment.consistentOn_of_extendsPA
            (PartialAssignment.consistentOn_symm hadj) hv_ext
        have hle : (w.val.support ∩ τ.support).card ≤ r := by
          rw [← hτsz]; exact Finset.card_le_card Finset.inter_subset_right
        by_cases hfull : (w.val.support ∩ τ.support).card = r
        · refine Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩)
          obtain ⟨x, _, hxw, hxt⟩ := PartialAssignment.consistentOn_iff.mp hw_cons
          have hsub : τ.support ⊆ w.val.support :=
            Finset.inter_eq_right.mp
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
          exact PartialAssignment.extendsPA_of_extends_of_size_eq hxw hxt hsub
        · let j : Fin r := ⟨r - (w.val.support ∩ τ.support).card - 1, by omega⟩
          refine Or.inr ⟨j, mem_cfilter.mpr ⟨Finset.mem_univ _, hw_cons, ?_⟩⟩
          simp only [j]
          omega
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hle_div :
      ((cfilter (pigeonP n k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (pigeonHard n) κ τ).card : ℝ) ≤
        (1 / (1 - q)) * ((cfilter (pigeonP n k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) :=
    htile.trans (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1q, mul_comm] at hle_div
  exact hle_div

/-- Condition (2b) for `Pigeon`: restricting `(Pigeon_{N^4}, X_{N^4})` by any
`κ ∈ pigeonP (N^4) (N^4 - N)` is isomorphic (up to renaming pigeons and holes) to
`(Pigeon_N, X_N)`. -/
theorem pigeon_reducible_restrict {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {κ : ∀ N, (pigeonProblem.inst N).PA}
    (hκ : ∀ N ≥ N₀,
      κ N ∈ pigeonP (max N 1) (max N 1 - Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)))) :
    ReducibleOn pigeonProblem (fun N ↦ pigeonHard (max N 1))
      (pigeonProblem.restrict κ)
      (fun N ↦ SearchProblemInstance.restrictDomain (pigeonHard (max N 1)) (κ N)) := by
  classical
  let M : ℕ → ℕ := fun N ↦ N ^ 4
  have hM_ge : ∀ N ≥ N₀, N₀ ≤ M N := fun N hN ↦ by
    have h1 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) N
    exact hN.trans h1
  have hfloor : ∀ N : ℕ, Nat.floor (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = N := fun N ↦ by
    have hpow : (((N ^ 4 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) = (N : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hpow, Nat.floor_natCast]
  have hYne :
      (SearchProblemInstance.restrictDomain (pigeonHard (max (M N₀) 1)) (κ (M N₀))).Nonempty := by
    have hmem := hκ (M N₀) (hM_ge N₀ le_rfl)
    have hpinj : IsPigeonPartialInj (max (M N₀) 1) (κ (M N₀)) := (mem_pigeonP_iff.mp hmem).1
    obtain ⟨x, hxHard, hext⟩ := exists_hard_extends_of_partialInj (le_max_right _ _) hpinj
    refine ⟨PartialAssignment.unsubst (κ (M N₀)) x, ?_⟩
    change PartialAssignment.subst (κ (M N₀)) (PartialAssignment.unsubst (κ (M N₀)) x) ∈
      pigeonHard (max (M N₀) 1)
    rw [PartialAssignment.subst_unsubst hext]
    exact hxHard
  have hp_log : IsPolyLog (fun N ↦ max 1 (Nat.log 2 (M N))) := by
    refine (isPolyLog_const 1).max
      (((isPolyLog_const 4).mul (isPolyLog_log.add (isPolyLog_const 1))).mono ?_)
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [M]
    · have hpow : M N < 2 ^ (4 * (Nat.log 2 N + 1)) := by
        have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
        calc
          M N = N ^ 4 := rfl
          _ < (2 ^ (Nat.log 2 N + 1)) ^ 4 := Nat.pow_lt_pow_left hlt (by omega)
          _ = 2 ^ (4 * (Nat.log 2 N + 1)) := by rw [← pow_mul, mul_comm]
      have hMpos : 0 < M N := Nat.pow_pos hN
      exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (Nat.ne_of_gt hMpos)).mpr hpow)
  refine reducibleOn_of_eventually (fun N ↦ pigeonInst_isTotal (le_max_right N 1))
    (N₀ := N₀) (M := M) (p := fun N ↦ max 1 (Nat.log 2 (M N))) hp_log hYne fun N hN ↦ ?_
  have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
  have hMNge : N₀ ≤ M N := hM_ge N hN
  have hMN1 : max (M N) 1 = M N := Nat.max_eq_left (by omega)
  have hmem := hκ (M N) hMNge
  have hκp : IsPigeonPartialInj (max (M N) 1) (κ (M N)) := (mem_pigeonP_iff.mp hmem).1
  have hκsz : (κ (M N)).size = max (M N) 1 - N := by
    have hsz := (mem_pigeonP_iff.mp hmem).2
    rw [hfloor N] at hsz
    exact hsz
  have hlen : max (M N) 1 - (κ (M N)).size = max N 1 := by
    have hle : N ≤ M N := Nat.le_self_pow (by omega) N
    omega
  let ePigeon : Fin (max (M N) 1 - (κ (M N)).size) ≃ Fin (max N 1) := finCongr hlen
  have hcardH :
      Fintype.card (Fin (max N 1 - 1)) =
      Fintype.card { h : Fin (max (M N) 1 - 1) // h ∉ pigeonHoleImg (κ (M N)) } := by
    have hc : (Finset.univ \ pigeonHoleImg (κ (M N))).card = max N 1 - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        card_pigeonHoleImg_eq_size hκp, hκsz]
      have hle : N ≤ M N := Nat.le_self_pow (by omega) N
      omega
    rw [Fintype.card_fin, ← hc, ← Fintype.card_coe]
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun h ↦ by simp)).symm
  let eHole :
      Fin (max N 1 - 1) ≃ { h : Fin (max (M N) 1 - 1) // h ∉ pigeonHoleImg (κ (M N)) } :=
    Fintype.equivOfCardEq hcardH
  let mapSym : Option (Fin (max N 1 - 1)) → Option (Fin (max (M N) 1 - 1)) :=
    Option.map fun h ↦ (eHole h).val
  have hmapSym_inj : Function.Injective mapSym :=
    Option.map_injective (Subtype.val_injective.comp eHole.injective)
  let fallback : (pigeonProblem.inst N).Sol := Sum.inl ⟨0, by omega⟩
  let pr : PseudoReduction (pigeonProblem.inst N) ((pigeonProblem.restrict κ).inst (M N)) :=
    { f := fun j ↦ QueryTree.queryCoord (ePigeon j) mapSym
      g := fun o ↦ QueryTree.leaf <|
        match o with
        | .inl i' =>
          if hfree : κ (M N) i' = none then
            Sum.inl (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩))
          else fallback
        | .inr ⟨⟨i', j'⟩, hij'⟩ =>
          if hi : κ (M N) i' = none then
            if hj : κ (M N) j' = none then
              let i0 := ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hi⟩)
              let j0 := ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨j', hj⟩)
              if hne : i0 ≠ j0 then Sum.inr ⟨(i0, j0), hne⟩ else fallback
            else fallback
          else fallback }
  have hy_free : ∀ (x : (pigeonProblem.inst N).Input) (i' : Fin (max (M N) 1))
      (hfree : κ (M N) i' = none),
      PartialAssignment.subst (κ (M N)) (pr.evalF x) i' =
        mapSym (x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩))) := by
    intro x i' hfree
    rw [PartialAssignment.subst_of_none (κ (M N)) _ hfree]
    simp [pr, PseudoReduction.evalF_apply]
  refine ⟨pr, ?_, ?_, ?_⟩
  · intro x hx
    change Function.Bijective (PartialAssignment.subst (κ (M N)) (pr.evalF x))
    have hcard : Fintype.card (Fin (max (M N) 1)) =
        Fintype.card (Option (Fin (max (M N) 1 - 1))) := by
      simp only [Fintype.card_fin, Fintype.card_option]; omega
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ heq ↦ ?_, hcard⟩
    cases h1 : κ (M N) i₁ with
    | some a₁ =>
      cases h2 : κ (M N) i₂ with
      | some a₂ =>
        rw [PartialAssignment.subst_of_some _ _ h1, PartialAssignment.subst_of_some _ _ h2] at heq
        cases a₁ with
        | none => exact False.elim (hκp.1 i₁ h1)
        | some h => exact hκp.2 i₁ i₂ h h1 (heq ▸ h2)
      | none =>
        rw [PartialAssignment.subst_of_some _ _ h1, hy_free x i₂ h2] at heq
        cases a₁ with
        | none => exact False.elim (hκp.1 i₁ h1)
        | some h =>
          cases hx2 : x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i₂, h2⟩)) with
          | none => simp [mapSym, hx2] at heq
          | some h0 =>
            simp only [mapSym, hx2, Option.map_some, Option.some.injEq] at heq
            exact False.elim ((eHole h0).property (heq ▸ mem_pigeonHoleImg_iff.mpr ⟨i₁, h1⟩))
    | none =>
      cases h2 : κ (M N) i₂ with
      | some a₂ =>
        rw [hy_free x i₁ h1, PartialAssignment.subst_of_some _ _ h2] at heq
        cases a₂ with
        | none => exact False.elim (hκp.1 i₂ h2)
        | some h =>
          cases hx1 : x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i₁, h1⟩)) with
          | none => simp [mapSym, hx1] at heq
          | some h0 =>
            simp only [mapSym, hx1, Option.map_some, Option.some.injEq] at heq
            exact False.elim ((eHole h0).property (heq.symm ▸ mem_pigeonHoleImg_iff.mpr ⟨i₂, h2⟩))
      | none =>
        rw [hy_free x i₁ h1, hy_free x i₂ h2] at heq
        have hEq := ePigeon.injective (hx.1 (hmapSym_inj heq))
        have hsub := (PartialAssignment.freeCoordEquiv (κ (M N))).symm.injective hEq
        exact congrArg Subtype.val hsub
  · intro x _ o ho
    cases o with
    | inl i' =>
      cases hfree : κ (M N) i' with
      | some a =>
        change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = none at ho
        rw [PartialAssignment.subst_of_some _ _ hfree] at ho
        exact False.elim (hκp.1 i' (ho ▸ hfree))
      | none =>
        change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' = none at ho
        rw [hy_free x i' hfree] at ho
        have hxnone :
            x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩)) = none := by
          cases hval : x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hfree⟩))
          · rfl
          · simp [mapSym, hval] at ho
        simpa [pr, PseudoReduction.evalG_apply, hfree] using hxnone
    | inr p =>
      rcases p with ⟨⟨i', j'⟩, hij'⟩
      change PartialAssignment.subst (κ (M N)) (pr.evalF x) i' =
          PartialAssignment.subst (κ (M N)) (pr.evalF x) j' at ho
      cases hi : κ (M N) i' with
      | some a₁ =>
        cases hj : κ (M N) j' with
        | some a₂ =>
          rw [PartialAssignment.subst_of_some _ _ hi, PartialAssignment.subst_of_some _ _ hj] at ho
          cases a₁ with
          | none => exact False.elim (hκp.1 i' hi)
          | some h => exact False.elim (hij' (hκp.2 i' j' h hi (ho ▸ hj)))
        | none =>
          rw [PartialAssignment.subst_of_some _ _ hi, hy_free x j' hj] at ho
          cases a₁ with
          | none => exact False.elim (hκp.1 i' hi)
          | some h =>
            cases hxj :
                x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨j', hj⟩)) with
            | none => simp [mapSym, hxj] at ho
            | some h0 =>
              simp only [mapSym, hxj, Option.map_some, Option.some.injEq] at ho
              exact False.elim ((eHole h0).property (ho ▸ mem_pigeonHoleImg_iff.mpr ⟨i', hi⟩))
      | none =>
        cases hj : κ (M N) j' with
        | some a₂ =>
          rw [hy_free x i' hi, PartialAssignment.subst_of_some _ _ hj] at ho
          cases a₂ with
          | none => exact False.elim (hκp.1 j' hj)
          | some h =>
            cases hxi :
                x (ePigeon ((PartialAssignment.freeCoordEquiv (κ (M N))).symm ⟨i', hi⟩)) with
            | none => simp [mapSym, hxi] at ho
            | some h0 =>
              simp only [mapSym, hxi, Option.map_some, Option.some.injEq] at ho
              exact False.elim
                ((eHole h0).property (ho.symm ▸ mem_pigeonHoleImg_iff.mpr ⟨j', hj⟩))
        | none =>
          rw [hy_free x i' hi, hy_free x j' hj] at ho
          simpa [pr, PseudoReduction.evalG_apply, hi, hj, hij'] using hmapSym_inj ho
  · rw [PseudoReduction.complexity_le_iff]
    refine ⟨?_, le_max_right _ _⟩
    refine le_trans ?_ (le_max_left 1 (Nat.log 2 (M N)))
    rw [PseudoReduction.depth_le_iff]
    exact ⟨fun j ↦ QueryTree.depth_queryCoord_le _ _, fun _ ↦ by simp [pr]⟩

/-! ### Headline Theorem for `PPP` (`Pigeon`) -/

/-- Asymptotic helper: for any polylogarithmic `r`, `r(N) * ⌊N^{1/4}⌋² / (N - ⌊N^{1/4}⌋ - r(N) + 1)
* N^{1/5} → 0` as `N → ∞`. -/
theorem pigeon_ratio_tendsto_zero {r : ℕ → ℕ} (hr : IsPolyLog r) :
    Tendsto (fun N : ℕ ↦
      (((r N : ℝ) * ((Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) : ℕ) : ℝ) ^ 2) /
        ((N - Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4)) - r N + 1 : ℕ) : ℝ)) *
        (N : ℝ) ^ ((1 : ℝ) / 5)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ (r N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 10)) atTop (nhds 0) :=
    hr.div_rpow_tendsto_zero (by norm_num)
  have h2 : Tendsto (fun N : ℕ ↦ (r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
    hr.div_rpow_tendsto_zero (by norm_num)
  have h3 : Tendsto (fun N : ℕ ↦ ((1 : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 4))) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    exact h0.congr fun N ↦ by rw [Real.rpow_neg (Nat.cast_nonneg N), one_div]
  have hev_r : ∀ᶠ N : ℕ in atTop, (r N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) < 1 / 4 :=
    h2.eventually (gt_mem_nhds (by norm_num))
  have hev_s : ∀ᶠ N : ℕ in atTop, (1 : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 4) < 1 / 4 :=
    h3.eventually (gt_mem_nhds (by norm_num))
  refine squeeze_zero_norm' (a := fun N : ℕ ↦ 2 * ((r N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 10))) ?_
    (by simpa [mul_zero] using h1.const_mul (2 : ℝ))
  filter_upwards [eventually_ge_atTop 16, hev_r, hev_s] with N hN hrN hsN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  set s := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
  have hs_le : (s : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hs2_le : (s : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    calc
      (s : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hs_le_quarter : (s : ℝ) ≤ (N : ℝ) / 4 := by
    have hpow_pos : 0 < (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have h1' : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = 1 / (N : ℝ) ^ ((3 : ℝ) / 4) := by
      field_simp [hNpos.ne', hpow_pos.ne']
      linarith
    have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [h1']
    have := (div_lt_iff₀ hNpos).mp hlt
    linarith
  have hr_le_quarter : (r N : ℝ) ≤ (N : ℝ) / 4 := by
    have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have hlt : (r N : ℝ) < (1 / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := (div_lt_iff₀ hpow_pos).mp hrN
    have hle1 : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    linarith
  have hsr_le : s + r N ≤ N := by
    have hR : (s : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hR
  have hden_ge : (N : ℝ) / 2 ≤ ((N - s - r N + 1 : ℕ) : ℝ) := by
    have hcast : ((N - s - r N + 1 : ℕ) : ℝ) = (N : ℝ) - (s : ℝ) - (r N : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have hden_pos : (0 : ℝ) < ((N - s - r N + 1 : ℕ) : ℝ) := by linarith
  have hN2_pos : (0 : ℝ) < (N : ℝ) / 2 := by positivity
  calc
    ((r N : ℝ) * (s : ℝ) ^ 2) / ((N - s - r N + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 5)
        ≤ ((r N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) / ((N : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 5) := by
          gcongr
    _ = 2 * ((r N : ℝ) / (N : ℝ) ^ ((3 : ℝ) / 10)) := by
          have hexp :
              (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 10) =
                (N : ℝ) := by
            rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
            norm_num
          have h310 : (N : ℝ) ^ ((3 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
          field_simp [hNpos.ne', h310]
          calc
            (r N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 5) *
                (N : ℝ) ^ ((3 : ℝ) / 10)
                = (r N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 5) *
                    (N : ℝ) ^ ((3 : ℝ) / 10)) := by ring
            _ = (r N : ℝ) * (N : ℝ) := by rw [hexp]

/-- Main `PPP` theorem (Section 4.1, `arxiv_1.tex:399-416`): for any `S ∈ TFNP`, if `Pigeon` is not
deterministically reducible to `S`, then `Pigeon` is not randomized-reducible to `S`. -/
theorem pigeon_no_randReducible_of_no_reducible {S : SearchProblem} (hS : S.InTFNP)
    (hNoRed : ¬ Reducible pigeonProblem S) :
    ¬ RandReducible pigeonProblem S := by
  have hNoHard : ¬ ReducibleFrom pigeonProblem (fun N ↦ pigeonHard (max N 1)) S := by
    intro hred
    apply hNoRed
    refine (reducibleFrom_iff_of_dense_subset pigeonProblem_inTFNP hS
      (fun _ _ _ ↦ Set.mem_univ _) fun p _ ↦ ?_).mp hred
    refine ⟨2, fun N hN ρ hnw _ _ ↦ ?_⟩
    have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
    have hpinj : IsPigeonPartialInj (max N 1) ρ :=
      (pigeon_not_isWitnessing_iff (by omega) ρ).mp hnw
    exact exists_hard_extends_of_partialInj (le_max_right N 1) hpinj
  have hNoRandHard : ¬ RandReducibleFrom pigeonProblem (fun N ↦ pigeonHard (max N 1)) S := by
    refine no_randReducible_of_no_reducible pigeonProblem_inTFNP hS hNoHard fun p hp ↦ ?_
    let r : ℕ → ℕ := fun N ↦ max (p N) 1
    have hr : IsPolyLog r := hp.max (isPolyLog_const 1)
    let s : ℕ → ℕ := fun N ↦ Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
    let η : ℕ → ℝ := fun N ↦
      ((r N : ℝ) * (s N : ℝ) ^ 2) / ((N - s N - r N + 1 : ℕ) : ℝ)
    have hη_lim : Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ ((1 : ℝ) / 5)) atTop (nhds 0) :=
      pigeon_ratio_tendsto_zero hr
    have hr_div :
        Tendsto (fun N : ℕ ↦ ((r N : ℝ) + 2) / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have h1 := hr.div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      have h2 := (isPolyLog_const 2).div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 4)
      simpa [add_div] using h1.add h2
    have hη_lt1 : ∀ᶠ N : ℕ in atTop, η N < 1 := by
      have hev := hη_lim.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [eventually_ge_atTop 1, hev] with N hN hlt
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      have hη_nn : 0 ≤ η N := by positivity
      nlinarith
    have hev_all : ∀ᶠ N : ℕ in atTop,
        16 ≤ N ∧ r N + 1 ≤ s N ∧ s N + r N ≤ N ∧ η N < 1 := by
      have hsmall := hr_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
      have hsmall_s := hinv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [eventually_ge_atTop 16, hsmall, hsmall_s, hη_lt1] with N hN hrlt hslt hηlt
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hpow_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      have hr2 : (r N : ℝ) + 2 < (1 / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
        (div_lt_iff₀ hpow_pos).mp hrlt
      have hs_gt : (N : ℝ) ^ ((1 : ℝ) / 4) - 1 < (s N : ℝ) := Nat.sub_one_lt_floor _
      have hrs : r N + 1 ≤ s N := by
        have hltR : (r N : ℝ) + 1 < (s N : ℝ) := by
          have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            calc
              (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
                have h24 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
                rw [← h24, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
                Real.rpow_le_rpow (by norm_num) h16 (by norm_num)
          linarith
        exact_mod_cast hltR.le
      have hsr : s N + r N ≤ N := by
        have hs_le : (s N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
        have hpow_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) / 4 := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) = (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
            rw [Real.rpow_neg hNpos.le, ← one_div]
            have hmul : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            have h34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
            field_simp [hNpos.ne', h34]
            linarith
          have hlt : (N : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) < 1 / 4 := by rwa [h1]
          have := (div_lt_iff₀ hNpos).mp hlt
          linarith
        have hR : (s N : ℝ) + (r N : ℝ) ≤ (N : ℝ) := by linarith
        exact_mod_cast hR
      exact ⟨hN, hrs, hsr, hηlt⟩
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨N₀, hN₀⟩ := hev_all
    have hN₀ge : 2 ≤ N₀ := by have := (hN₀ N₀ le_rfl).1; omega
    let P₁ : ∀ N, Finset (pigeonProblem.inst N).PA := fun N ↦ pigeonP (max N 1) (r N)
    let P₂ : ∀ N, Finset (pigeonProblem.inst N).PA := fun N ↦ pigeonP (max N 1) (max N 1 - s N)
    refine ⟨N₀, P₁, P₂, ?_, ?_, ?_, (1 : ℝ) / 5, η, by norm_num, hη_lim, ?_⟩
    · intro N hN ρ hnw hsz _
      obtain ⟨hN16, hrs, hsr, _⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      have hρp : IsPigeonPartialInj (max N 1) ρ :=
        (pigeon_not_isWitnessing_iff (by omega) ρ).mp hnw
      refine ⟨cfilter (P₁ N) fun τ ↦ PartialAssignment.ExtendsPA τ ρ, cfilter_subset _ _,
        fun x hx ↦ ?_⟩
      constructor
      · intro hext
        obtain ⟨τ, hτ, hτρ, hxτ⟩ := pigeon_exists_refine (m := r N) hx hρp
          (hsz.trans (le_max_left (p N) 1)) (by omega) hext
        exact ⟨τ, mem_cfilter.mpr ⟨hτ, hτρ⟩, hxτ⟩
      · rintro ⟨τ, hτ, hxτ⟩
        exact PartialAssignment.extends_of_extendsPA hxτ (mem_cfilter.mp hτ).2
    · intro κ hκ
      exact pigeon_reducible_restrict hN₀ge hκ
    · intro N hN
      obtain ⟨hN16, hrs, hsr, _⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      have hs1 : 1 ≤ s N := by
        have hr1 : 1 ≤ r N := le_max_right (p N) 1
        omega
      exact pigeon_uniformExtension (le_max_right N 1) (by omega)
    · intro N hN T hT
      obtain ⟨hN16, hrs, hsr, hηlt⟩ := hN₀ N hN
      have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
      have hr1 : 1 ≤ r N := le_max_right (p N) 1
      have hbound := pigeon_tiling_bound (n := max N 1) (r := r N) (s := s N)
        (by omega) hr1 hrs (by omega) (by simpa [hN1, η] using hηlt) hT
      simpa [hN1, η, P₂] using hbound
  intro hRand
  exact hNoRandHard (randReducibleOn_of_subset (fun _ _ _ ↦ Set.mem_univ _) hRand)

/-- Equivalence of deterministic and randomized reducibility from `Pigeon` to any `S ∈ TFNP`. -/
theorem pigeon_reducible_iff_randReducible {S : SearchProblem} (hS : S.InTFNP) :
    Reducible pigeonProblem S ↔ RandReducible pigeonProblem S :=
  ⟨randReducibleOn_of_reducibleOn, fun h ↦ by
    by_contra hno
    exact pigeon_no_randReducible_of_no_reducible hS hno h⟩

end Papers.arxiv_2606_04697
