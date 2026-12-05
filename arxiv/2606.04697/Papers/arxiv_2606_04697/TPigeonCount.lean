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

public import Papers.arxiv_2606_04697.TPigeonSymmetry
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B Stratum Counting and Tiling Bound for `t-Pigeon` (`t-PPP`)

This module formalizes Appendix B and Condition (2d) of Section 4.3 (`arxiv_1.tex:737-748,
879-906`):

* `tPigeon_stratum_card_mul`, `tPigeon_stratum_card`: exact Appendix B stratum counting formula via
  labeled fiber embeddings.
* `tPigeon_appendix_b_step_nat`, `tPigeon_appendix_b_step_real`: exact step identity and elementary
  ratio bound `a(l + 1) * (N - s - r + 1) ≤ a(l) * (r * (2e)^{t - 1} * s^t)`.
* `tPigeon_tiling_bound`: Condition (2d) via Lemma 6 (`tiling_optimality`) and stabilizer
  transitivity (`exists_stab_perm_tPigeon`).
-/

public section

namespace Papers.arxiv_2606_04697

/-! ### Elementary Arithmetic Helpers -/

private theorem descFactorial_add_eq (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
    ring

private theorem pow_div_factorial_le_exp (q : ℕ) :
    ((q : ℝ) ^ q) / (q.factorial : ℝ) ≤ Real.exp q := by
  have hterm :
      ((q : ℝ) ^ q) / (q.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (q + 1), (q : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (q : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))
  exact hterm.trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg q) (q + 1))

/-! ### Appendix B: Exact Stratum Counting Helpers -/

/-- Reconstruct a partial assignment from common holes `C ⊆ used(τ)`, new holes
`D ⊆ univ \ used(τ)`, and a pigeon embedding `f : D × Fin (t - 1) ↪ {i // i ∉ τ.support}`. -/
private noncomputable def tPigeonBuildPA {N t : ℕ} (τ : (tPigeonInst N t).PA)
    (C D : Finset (Fin N))
    (f : (D × Fin (t - 1)) ↪ { i : Fin ((t - 1) * N + 1) // i ∉ τ.support }) :
    (tPigeonInst N t).PA := by
  classical
  exact fun i ↦
    if _ : i ∈ τ.support then
      match τ i with
      | some (some h) => if h ∈ C then some (some h) else none
      | _ => none
    else
      if hex : ∃ p : D × Fin (t - 1), (f p).val = i then some (some hex.choose.1.val) else none

private theorem tPigeonBuildPA_fiber {N t : ℕ} {τ : (tPigeonInst N t).PA}
    (hτp : IsTPigeonFullGroup N t τ) {C D : Finset (Fin N)}
    (hCD_disj : Disjoint C D)
    (f : (D × Fin (t - 1)) ↪ { i : Fin ((t - 1) * N + 1) // i ∉ τ.support }) (h : Fin N) :
    tPigeonFiber (tPigeonBuildPA τ C D f) h =
      if h ∈ C then tPigeonFiber τ h
      else if hhD : h ∈ D then
        Finset.univ.image fun j : Fin (t - 1) ↦ (f (⟨h, hhD⟩, j)).val
      else ∅ := by
  classical
  ext i
  by_cases hhC : h ∈ C
  · simp only [hhC, ↓reduceIte, mem_tPigeonFiber_iff, tPigeonBuildPA]
    by_cases hi : i ∈ τ.support
    · simp only [hi, ↓reduceDIte]
      cases hτi : τ i with
      | none => simp [PartialAssignment.mem_support_iff, hτi] at hi
      | some a =>
        cases a with
        | none => exact False.elim (hτp.1 i hτi)
        | some h' =>
          by_cases hh'C : h' ∈ C
          · simp [hh'C]
          · simp only [hh'C, ↓reduceIte, reduceCtorEq, false_iff, Option.some.injEq]
            rintro rfl
            exact hh'C hhC
    · have hnotτ : τ i ≠ some (some h) := fun h1 ↦
        hi (PartialAssignment.mem_support_iff.mpr (by simp [h1]))
      simp only [hi, ↓reduceDIte, hnotτ, iff_false]
      split_ifs with hex
      · intro heq
        have hhh : hex.choose.1.val = h := Option.some.inj (Option.some.inj heq)
        exact Finset.disjoint_left.mp hCD_disj hhC (hhh ▸ hex.choose.1.property)
      · simp
  · simp only [hhC, ↓reduceIte, mem_tPigeonFiber_iff, tPigeonBuildPA]
    by_cases hhD : h ∈ D
    · simp only [hhD, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      by_cases hi : i ∈ τ.support
      · simp only [hi, ↓reduceDIte]
        have hnoex : ¬ ∃ j : Fin (t - 1), (f (⟨h, hhD⟩, j)).val = i := by
          rintro ⟨j, hj⟩
          exact (f (⟨h, hhD⟩, j)).property (hj.symm ▸ hi)
        simp only [hnoex, iff_false]
        cases hτi : τ i with
        | none => simp
        | some a =>
          cases a with
          | none => simp
          | some h' =>
            by_cases hh'C : h' ∈ C
            · simp only [hh'C, ↓reduceIte, Option.some.injEq]
              rintro rfl
              exact hhC hh'C
            · simp [hh'C]
      · simp only [hi, ↓reduceDIte]
        constructor
        · intro hEq
          split_ifs at hEq with hex
          have hhh : hex.choose.1.val = h := Option.some.inj (Option.some.inj hEq)
          have hsub : hex.choose.1 = ⟨h, hhD⟩ := Subtype.ext hhh
          refine ⟨hex.choose.2, ?_⟩
          have hp : (⟨h, hhD⟩, hex.choose.2) = hex.choose := Prod.ext hsub.symm rfl
          rw [hp]
          exact hex.choose_spec
        · rintro ⟨j, rfl⟩
          have hex : ∃ p : D × Fin (t - 1), (f p).val = (f (⟨h, hhD⟩, j)).val :=
            ⟨(⟨h, hhD⟩, j), rfl⟩
          simp only [hex, ↓reduceDIte, Option.some.injEq]
          have hinj := f.injective (Subtype.ext hex.choose_spec)
          exact congrArg (fun p : D × Fin (t - 1) ↦ p.1.val) hinj
    · simp only [hhD, ↓reduceDIte, Finset.notMem_empty, iff_false]
      by_cases hi : i ∈ τ.support
      · simp only [hi, ↓reduceDIte]
        cases hτi : τ i with
        | none => simp
        | some a =>
          cases a with
          | none => simp
          | some h' =>
            by_cases hh'C : h' ∈ C
            · simp only [hh'C, ↓reduceIte, Option.some.injEq]
              rintro rfl
              exact hhC hh'C
            · simp [hh'C]
      · simp only [hi, ↓reduceDIte]
        split_ifs with hex
        · intro hEq
          have hhh : hex.choose.1.val = h := Option.some.inj (Option.some.inj hEq)
          exact hhD (hhh ▸ hex.choose.1.property)
        · simp

private theorem tPigeonBuildPA_props {N t k : ℕ} (ht : 2 ≤ t) {τ : (tPigeonInst N t).PA}
    (hτp : IsTPigeonFullGroup N t τ) {C D : Finset (Fin N)}
    (hCsub : C ⊆ tPigeonUsedHoles τ) (hDsub : D ⊆ Finset.univ \ tPigeonUsedHoles τ)
    (hCD_card : C.card + D.card = k)
    (f : (D × Fin (t - 1)) ↪ { i : Fin ((t - 1) * N + 1) // i ∉ τ.support }) :
    tPigeonBuildPA τ C D f ∈ tPigeonP N t k ∧
    PartialAssignment.ConsistentOn (tPigeonHard N t) (tPigeonBuildPA τ C D f) τ ∧
    tPigeonUsedHoles (tPigeonBuildPA τ C D f) = C ∪ D ∧
    tPigeonUsedHoles (tPigeonBuildPA τ C D f) ∩ tPigeonUsedHoles τ = C ∧
    tPigeonUsedHoles (tPigeonBuildPA τ C D f) \ tPigeonUsedHoles τ = D := by
  classical
  have hCD_disj : Disjoint C D := by
    rw [Finset.disjoint_left]
    intro x hxC hxD
    exact (Finset.mem_sdiff.mp (hDsub hxD)).2 (hCsub hxC)
  have hnone : ∀ i, tPigeonBuildPA τ C D f i ≠ some none := fun i hEq ↦ by
    simp only [tPigeonBuildPA] at hEq
    by_cases hi : i ∈ τ.support
    · simp only [hi, ↓reduceDIte] at hEq
      cases hτi : τ i with
      | none => simp [hτi] at hEq
      | some a =>
        cases a with
        | none => simp [hτi] at hEq
        | some h => by_cases hhC : h ∈ C <;> simp [hτi, hhC] at hEq
    · simp only [hi, ↓reduceDIte] at hEq
      by_cases hex : ∃ p : D × Fin (t - 1), (f p).val = i <;> simp [hex] at hEq
  have hfull : IsTPigeonFullGroup N t (tPigeonBuildPA τ C D f) := by
    refine ⟨hnone, fun h ↦ ?_⟩
    rw [tPigeonBuildPA_fiber hτp hCD_disj f h]
    by_cases hhC : h ∈ C
    · right; simp [hhC, tPigeonFullGroup_fiber_card hτp (hCsub hhC)]
    · by_cases hhD : h ∈ D
      · right
        simp only [hhC, ↓reduceIte, hhD, ↓reduceDIte]
        rw [Finset.card_image_of_injective]
        · simp [Fintype.card_fin]
        · intro j₁ j₂ hEq
          exact congrArg Prod.snd (f.injective (Subtype.ext hEq))
      · left; simp [hhC, hhD]
  have hused : tPigeonUsedHoles (tPigeonBuildPA τ C D f) = C ∪ D := by
    ext h
    rw [← tPigeonFiber_nonempty_iff, tPigeonBuildPA_fiber hτp hCD_disj f h, Finset.mem_union]
    by_cases hhC : h ∈ C
    · simp only [hhC, ↓reduceIte, true_or, iff_true]
      exact tPigeonFiber_nonempty_iff.mpr (hCsub hhC)
    · by_cases hhD : h ∈ D
      · simp only [hhC, ↓reduceIte, hhD, ↓reduceDIte, or_true, iff_true]
        exact Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
      · simp [hhC, hhD]
  have hinter : tPigeonUsedHoles (tPigeonBuildPA τ C D f) ∩ tPigeonUsedHoles τ = C := by
    rw [hused]
    ext h
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hC | hD, hT⟩
      · exact hC
      · exact False.elim ((Finset.mem_sdiff.mp (hDsub hD)).2 hT)
    · intro hC
      exact ⟨Or.inl hC, hCsub hC⟩
  have hsdiff : tPigeonUsedHoles (tPigeonBuildPA τ C D f) \ tPigeonUsedHoles τ = D := by
    rw [hused]
    ext h
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hC | hD, hT⟩
      · exact False.elim (hT (hCsub hC))
      · exact hD
    · intro hD
      exact ⟨Or.inr hD, (Finset.mem_sdiff.mp (hDsub hD)).2⟩
  have hcard : (tPigeonUsedHoles (tPigeonBuildPA τ C D f)).card = k := by
    rw [hused, Finset.card_union_of_disjoint hCD_disj, hCD_card]
  have hcons : PartialAssignment.ConsistentOn (tPigeonHard N t) (tPigeonBuildPA τ C D f) τ := by
    rw [tPigeon_consistentOn_iff hfull hτp]
    refine ⟨fun i a b h1 h2 ↦ ?_, fun h hh ↦ ?_⟩
    · have hi : i ∈ τ.support := PartialAssignment.mem_support_iff.mpr (by simp [h2])
      simp only [tPigeonBuildPA, hi, ↓reduceDIte, h2] at h1
      cases b with
      | none => exact False.elim (hτp.1 i h2)
      | some h =>
        by_cases hhC : h ∈ C
        · simp only [hhC, ↓reduceIte, Option.some.injEq] at h1
          exact h1.symm
        · simp [hhC] at h1
    · rw [hinter] at hh
      rw [tPigeonBuildPA_fiber hτp hCD_disj f h]
      simp only [hh, ↓reduceIte]
  exact ⟨mem_tPigeonP_iff.mpr ⟨hfull, hcard⟩, hcons, hused, hinter, hsdiff⟩

/-! ### Appendix B: Exact Stratum Counting for `t-Pigeon` -/

/-- Exact Appendix B stratum count (`arxiv_1.tex:885-889`), multiplied by `((t - 1)!)^m` to stay
entirely in `ℕ`: for `τ ∈ tPigeonP N t r`, `m = k - (r - l)`, and `q = t - 1`,
`|S_l| * (q!)^m = C(r, l) * C(N - r, m) * (q * (N - r) + 1).descFactorial (q * m)`. -/
theorem tPigeon_stratum_card_mul {N t r k l : ℕ} (ht : 2 ≤ t) (hlr : l ≤ r)
    (hlk : r - l ≤ k) {τ : (tPigeonInst N t).PA} (hτ : τ ∈ tPigeonP N t r) :
    (cfilter (tPigeonP N t k) fun κ ↦
      PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
      (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l).card *
      ((t - 1).factorial ^ (k - (r - l))) =
    r.choose l * (N - r).choose (k - (r - l)) *
      ((t - 1) * (N - r) + 1).descFactorial ((t - 1) * (k - (r - l))) := by
  classical
  have hτp : IsTPigeonFullGroup N t τ := (mem_tPigeonP_iff.mp hτ).1
  have hτc : (tPigeonUsedHoles τ).card = r := (mem_tPigeonP_iff.mp hτ).2
  have hrN : r ≤ N := by
    rw [← hτc]
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_fin])
  let q := t - 1
  let m := k - (r - l)
  let Stratum := { κ : (tPigeonInst N t).PA //
    κ ∈ tPigeonP N t k ∧ PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
      (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l }
  let Labeled := Σ κ : Stratum,
    ∀ h : { x : Fin N // x ∈ tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ },
      Fin q ≃ tPigeonFiber κ.val h.val
  let TSet := { C : Finset (Fin N) // C ⊆ tPigeonUsedHoles τ ∧ C.card = r - l }
  let DSet := { D : Finset (Fin N) // D ⊆ Finset.univ \ tPigeonUsedHoles τ ∧ D.card = m }
  let Free := { i : Fin ((t - 1) * N + 1) // i ∉ τ.support }
  let RHS := Σ CD : TSet × DSet, (CD.2.val × Fin q) ↪ Free
  have hcard_free : Fintype.card Free = q * (N - r) + 1 := by
    have hτsz : τ.size = q * r := by
      have := tPigeonFullGroup_size hτp
      rw [hτc] at this
      exact this
    have hEq : (Finset.univ \ τ.support).card = q * (N - r) + 1 := by
      have hlen : (tPigeonInst N t).inputLen = q * N + 1 := rfl
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        ← PartialAssignment.size_eq_card_support, hτsz]
      have hmul : q * r + q * (N - r) = q * N := by
        rw [← mul_add, Nat.add_sub_of_le hrN]
      omega
    rw [← hEq, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by simp)
  have hcard_L : Fintype.card Labeled = Fintype.card Stratum * (q.factorial ^ m) := by
    rw [Fintype.card_sigma]
    have hfib : ∀ κ : Stratum,
        Fintype.card (∀ h : { x : Fin N // x ∈ tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ },
          Fin q ≃ tPigeonFiber κ.val h.val) = q.factorial ^ m := fun κ ↦ by
      rw [Fintype.card_pi]
      have hcard_d : (tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ).card = m := by
        rw [Finset.card_sdiff, Finset.inter_comm, κ.property.2.2,
          (mem_tPigeonP_iff.mp κ.property.1).2]
      have hterm : ∀ h : { x : Fin N // x ∈ tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ },
          Fintype.card (Fin q ≃ tPigeonFiber κ.val h.val) = q.factorial := fun h ↦ by
        have hκp := (mem_tPigeonP_iff.mp κ.property.1).1
        have hhκ : h.val ∈ tPigeonUsedHoles κ.val := (Finset.mem_sdiff.mp h.property).1
        have hc : Fintype.card (tPigeonFiber κ.val h.val) = q := by
          rw [Fintype.card_coe, tPigeonFullGroup_fiber_card hκp hhκ]
        let e : Fin q ≃ tPigeonFiber κ.val h.val :=
          Fintype.equivOfCardEq (by rw [Fintype.card_fin, hc])
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin q)) e.symm),
          Fintype.card_perm, Fintype.card_fin]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_d]
    simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hcard_R :
      Fintype.card RHS =
        r.choose l * (N - r).choose m * (q * (N - r) + 1).descFactorial (q * m) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ CD : TSet × DSet,
        Fintype.card ((CD.2.val × Fin q) ↪ Free) = (q * (N - r) + 1).descFactorial (q * m) := by
      intro ⟨_, D⟩
      rw [Fintype.card_embedding_eq, hcard_free, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, D.property.2, mul_comm m q]
    simp_rw [hterm, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod]
    have hcardT : Fintype.card TSet = r.choose l := by
      have hEq : Fintype.card TSet = ((tPigeonUsedHoles τ).powersetCard (r - l)).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          (Equiv.subtypeEquivRight fun C ↦ by simp [Finset.mem_powersetCard])
      rw [hEq, Finset.card_powersetCard, hτc, Nat.choose_symm hlr]
    have hcardD : Fintype.card DSet = (N - r).choose m := by
      have hEq : Fintype.card DSet =
          ((Finset.univ \ tPigeonUsedHoles τ).powersetCard m).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          (Equiv.subtypeEquivRight fun D ↦ by simp [Finset.mem_powersetCard])
      rw [hEq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hτc]
    rw [hcardT, hcardD]
  let toRHS : Labeled → RHS := fun ⟨κ, eF⟩ ↦
    let hκp := (mem_tPigeonP_iff.mp κ.property.1).1
    let hκc := (mem_tPigeonP_iff.mp κ.property.1).2
    let hcons := (tPigeon_consistentOn_iff hκp hτp).mp κ.property.2.1
    let C : TSet := ⟨tPigeonUsedHoles κ.val ∩ tPigeonUsedHoles τ,
      Finset.inter_subset_right, κ.property.2.2⟩
    let D : DSet := ⟨tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ,
      fun h hh ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hh).2⟩, by
        rw [Finset.card_sdiff, Finset.inter_comm, κ.property.2.2, hκc]⟩
    let emb : (D.val × Fin q) ↪ Free :=
      { toFun := fun p ↦
          ⟨(eF p.1 p.2).val, fun hsupp ↦ by
            have hκi : κ.val (eF p.1 p.2).val = some (some p.1.val) :=
              mem_tPigeonFiber_iff.mp (eF p.1 p.2).property
            cases hτi : τ (eF p.1 p.2).val with
            | none => simp [PartialAssignment.mem_support_iff, hτi] at hsupp
            | some a =>
              have ha := hcons.1 _ _ _ hκi hτi
              have hhτ : p.1.val ∈ tPigeonUsedHoles τ :=
                mem_tPigeonUsedHoles_iff.mpr ⟨_, ha ▸ hτi⟩
              exact (Finset.mem_sdiff.mp p.1.property).2 hhτ⟩
        inj' := fun p₁ p₂ heq ↦ by
          have hval : (eF p₁.1 p₁.2).val = (eF p₂.1 p₂.2).val := congrArg Subtype.val heq
          have h1 : κ.val (eF p₁.1 p₁.2).val = some (some p₁.1.val) :=
            mem_tPigeonFiber_iff.mp (eF p₁.1 p₁.2).property
          have h2 : κ.val (eF p₂.1 p₂.2).val = some (some p₂.1.val) :=
            mem_tPigeonFiber_iff.mp (eF p₂.1 p₂.2).property
          rw [hval] at h1
          have hh : p₁.1 = p₂.1 :=
            Subtype.ext (Option.some.inj (Option.some.inj (h1.symm.trans h2)))
          rcases p₁ with ⟨h₁, j₁⟩
          rcases p₂ with ⟨h₂, j₂⟩
          dsimp only at hh hval
          subst hh
          exact Prod.ext rfl ((eF h₁).injective (Subtype.ext hval)) }
    ⟨(C, D), emb⟩
  let fromRHS : RHS → Labeled := fun ⟨⟨C, D⟩, f⟩ ↦
    have hCD_card : C.val.card + D.val.card = k := by rw [C.property.2, D.property.2]; omega
    have hCD_disj : Disjoint C.val D.val := by
      rw [Finset.disjoint_left]
      intro x hxC hxD
      exact (Finset.mem_sdiff.mp (D.property.1 hxD)).2 (C.property.1 hxC)
    have hp := tPigeonBuildPA_props ht hτp C.property.1 D.property.1 hCD_card f
    let κ : Stratum :=
      ⟨tPigeonBuildPA τ C.val D.val f, hp.1, hp.2.1, by rw [hp.2.2.2.1, C.property.2]⟩
    let eF : ∀ h : { x : Fin N // x ∈ tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ },
        Fin q ≃ tPigeonFiber κ.val h.val := fun h ↦
      have hhD : h.val ∈ D.val := hp.2.2.2.2 ▸ h.property
      have hhC : h.val ∉ C.val := fun hm ↦
        (Finset.mem_sdiff.mp (D.property.1 hhD)).2 (C.property.1 hm)
      have hfib : tPigeonFiber κ.val h.val =
          Finset.univ.image fun j : Fin q ↦ (f (⟨h.val, hhD⟩, j)).val := by
        rw [tPigeonBuildPA_fiber hτp hCD_disj f h.val]
        simp only [hhC, ↓reduceIte, hhD, ↓reduceDIte]
        rfl
      { toFun := fun j ↦
          ⟨(f (⟨h.val, hhD⟩, j)).val, by
            rw [hfib]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        invFun := fun i ↦
          have hex : ∃ j : Fin q, (f (⟨h.val, hhD⟩, j)).val = i.val := by
            have hi' : i.val ∈ Finset.univ.image fun j : Fin q ↦ (f (⟨h.val, hhD⟩, j)).val := by
              rw [← hfib]; exact i.property
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi'
            exact ⟨j, hj⟩
          hex.choose
        left_inv := fun j ↦ by
          dsimp only
          have hex : ∃ j' : Fin q, (f (⟨h.val, hhD⟩, j')).val = (f (⟨h.val, hhD⟩, j)).val :=
            ⟨j, rfl⟩
          exact congrArg Prod.snd (f.injective (Subtype.ext hex.choose_spec))
        right_inv := fun i ↦ by
          dsimp only
          have hex : ∃ j : Fin q, (f (⟨h.val, hhD⟩, j)).val = i.val := by
            have hi' : i.val ∈ Finset.univ.image fun j : Fin q ↦ (f (⟨h.val, hhD⟩, j)).val := by
              rw [← hfib]; exact i.property
            obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi'
            exact ⟨j, hj⟩
          exact Subtype.ext hex.choose_spec }
    ⟨κ, eF⟩
  have hEquiv : Labeled ≃ RHS :=
    { toFun := toRHS
      invFun := fromRHS
      left_inv := fun ⟨κ, eF⟩ ↦ by
        have hκp := (mem_tPigeonP_iff.mp κ.property.1).1
        have hcons := (tPigeon_consistentOn_iff hκp hτp).mp κ.property.2.1
        have hκ_eq : (fromRHS (toRHS ⟨κ, eF⟩)).1 = κ := by
          apply Subtype.ext
          set CD := (toRHS ⟨κ, eF⟩).1
          set emb := (toRHS ⟨κ, eF⟩).2
          have hCD_disj : Disjoint CD.1.val CD.2.val := by
            rw [Finset.disjoint_left]
            intro x hxC hxD
            exact (Finset.mem_sdiff.mp (CD.2.property.1 hxD)).2 (CD.1.property.1 hxC)
          have hCD_card : CD.1.val.card + CD.2.val.card = k := by
            rw [CD.1.property.2, CD.2.property.2]; omega
          have hbp := tPigeonBuildPA_props ht hτp CD.1.property.1 CD.2.property.1 hCD_card emb
          have hnone1 : ∀ i, tPigeonBuildPA τ CD.1.val CD.2.val emb i ≠ some none :=
            (mem_tPigeonP_iff.mp hbp.1).1.1
          have hfib_eq : ∀ h : Fin N,
              tPigeonFiber (tPigeonBuildPA τ CD.1.val CD.2.val emb) h = tPigeonFiber κ.val h := by
            intro h
            rw [tPigeonBuildPA_fiber hτp hCD_disj emb h]
            by_cases hhC : h ∈ CD.1.val
            · simp only [hhC, ↓reduceIte]
              exact (hcons.2 h hhC).symm
            · by_cases hhD : h ∈ CD.2.val
              · simp only [hhC, ↓reduceIte, hhD, ↓reduceDIte]
                ext i
                simp only [Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨j, rfl⟩
                  exact (eF ⟨h, hhD⟩ j).property
                · intro hi
                  refine ⟨(eF ⟨h, hhD⟩).symm ⟨i, hi⟩, ?_⟩
                  exact congrArg Subtype.val ((eF ⟨h, hhD⟩).apply_symm_apply ⟨i, hi⟩)
              · simp only [hhC, ↓reduceIte, hhD, ↓reduceDIte]
                have hnotκ : h ∉ tPigeonUsedHoles κ.val := fun hm ↦ by
                  by_cases hmτ : h ∈ tPigeonUsedHoles τ
                  · exact hhC (Finset.mem_inter.mpr ⟨hm, hmτ⟩)
                  · exact hhD (Finset.mem_sdiff.mpr ⟨hm, hmτ⟩)
                exact (Finset.not_nonempty_iff_eq_empty.mp
                  fun hne ↦ hnotκ (tPigeonFiber_nonempty_iff.mp hne)).symm
          change tPigeonBuildPA τ CD.1.val CD.2.val emb = κ.val
          funext i
          cases h1 : tPigeonBuildPA τ CD.1.val CD.2.val emb i with
          | none =>
            cases h2 : κ.val i with
            | none => rfl
            | some a =>
              cases a with
              | none => exact False.elim (hκp.1 i h2)
              | some h =>
                have hi1 := mem_tPigeonFiber_iff.mp ((hfib_eq h).symm ▸ mem_tPigeonFiber_iff.mpr h2)
                rw [h1] at hi1; cases hi1
          | some a =>
            cases a with
            | none => exact False.elim (hnone1 i h1)
            | some h =>
              exact (mem_tPigeonFiber_iff.mp (hfib_eq h ▸ mem_tPigeonFiber_iff.mpr h1)).symm
        refine Sigma.ext hκ_eq ?_
        have hheq : ∀ (κ' : Stratum)
            (eF' : ∀ h : { x : Fin N // x ∈ tPigeonUsedHoles κ'.val \ tPigeonUsedHoles τ },
              Fin q ≃ tPigeonFiber κ'.val h.val),
            κ' = κ →
            (∀ (h' : { x : Fin N // x ∈ tPigeonUsedHoles κ'.val \ tPigeonUsedHoles τ })
               (h : { x : Fin N // x ∈ tPigeonUsedHoles κ.val \ tPigeonUsedHoles τ }) (j : Fin q),
              h'.val = h.val → (eF' h' j).val = (eF h j).val) →
            HEq eF' eF := by
          rintro _ eF' rfl hpt
          refine heq_of_eq (funext fun h ↦ Equiv.ext fun j ↦ Subtype.ext (hpt h h j rfl))
        refine hheq _ _ hκ_eq fun h' h j hval ↦ ?_
        dsimp only [fromRHS, toRHS, Equiv.coe_fn_mk]
        exact congrArg (fun x ↦ (eF x j).val) (Subtype.ext hval)
      right_inv := fun ⟨⟨C, D⟩, f⟩ ↦ by
        have hCD_card : C.val.card + D.val.card = k := by rw [C.property.2, D.property.2]; omega
        have hp := tPigeonBuildPA_props ht hτp C.property.1 D.property.1 hCD_card f
        have hCD : (toRHS (fromRHS ⟨(C, D), f⟩)).1 = (C, D) :=
          Prod.ext (Subtype.ext hp.2.2.2.1) (Subtype.ext hp.2.2.2.2)
        refine Sigma.ext hCD ?_
        have hheq : ∀ (CD' : TSet × DSet) (f' : (CD'.2.val × Fin q) ↪ Free),
            CD' = (C, D) →
            (∀ (p' : CD'.2.val × Fin q) (p : D.val × Fin q),
              p'.1.val = p.1.val → p'.2 = p.2 → (f' p').val = (f p).val) →
            HEq f' f := by
          rintro _ f' rfl hpt
          refine heq_of_eq (Function.Embedding.ext fun p ↦ Subtype.ext (hpt p p rfl rfl))
        refine hheq _ _ hCD fun p' p h1 h2 ↦ ?_
        dsimp only [toRHS, fromRHS, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk]
        exact congrArg (fun q ↦ (f q).val) (Prod.ext (Subtype.ext h1) h2) }
  have hcard_stratum :
      Fintype.card Stratum =
        (cfilter (tPigeonP N t k) fun κ ↦
          PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
          (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun κ ↦ by simp [mem_cfilter, and_assoc])
  have hEq := Fintype.card_congr hEquiv
  rw [hcard_L, hcard_R, hcard_stratum] at hEq
  exact hEq

/-- Closed-form stratum cardinality `a_l` for `t-Pigeon` (`arxiv_1.tex:889`), independent of `τ`. -/
theorem tPigeon_stratum_card {N t r k l : ℕ} (ht : 2 ≤ t) (hlr : l ≤ r)
    (hlk : r - l ≤ k) {τ : (tPigeonInst N t).PA} (hτ : τ ∈ tPigeonP N t r) :
    (cfilter (tPigeonP N t k) fun κ ↦
      PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
      (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l).card =
    (r.choose l * (N - r).choose (k - (r - l)) *
      ((t - 1) * (N - r) + 1).descFactorial ((t - 1) * (k - (r - l)))) /
      ((t - 1).factorial ^ (k - (r - l))) := by
  have hm := tPigeon_stratum_card_mul ht hlr hlk hτ
  have hpos : 0 < (t - 1).factorial ^ (k - (r - l)) :=
    pow_pos (Nat.factorial_pos (t - 1)) _
  rw [← hm, Nat.mul_div_cancel _ hpos]

/-- Exact Appendix B step identity in `ℕ` (`arxiv_1.tex:890-898`). -/
theorem tPigeon_appendix_b_step_nat {N t r s l : ℕ} (ht : 2 ≤ t) (hl : l < r) (hrs : r ≤ s)
    (hsr : s + r ≤ N) {τ : (tPigeonInst N t).PA} (hτ : τ ∈ tPigeonP N t r) :
    let k := N - s
    let a : ℕ → ℕ := fun j ↦
      (cfilter (tPigeonP N t k) fun κ ↦
        PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
        (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - j).card
    a (l + 1) * ((l + 1) * (k - (r - l) + 1) * (t - 1).factorial) =
      a l * ((r - l) * (s - l) * ((t - 1) * (s - l) + 1).descFactorial (t - 1)) := by
  intro k a
  let q := t - 1
  let m := k - (r - l)
  have hm1 : k - (r - (l + 1)) = m + 1 := by omega
  have h0 := tPigeon_stratum_card_mul (k := k) (l := l) ht (by omega) (by omega) hτ
  have h1 := tPigeon_stratum_card_mul (k := k) (l := l + 1) ht (by omega) (by omega) hτ
  rw [hm1] at h1
  have hmul :
      (a (l + 1) * ((l + 1) * (m + 1) * q.factorial)) * (q.factorial ^ m) =
        (a l * ((r - l) * (s - l) * (q * (s - l) + 1).descFactorial q)) * (q.factorial ^ m) := by
    have hL :
        (a (l + 1) * ((l + 1) * (m + 1) * q.factorial)) * (q.factorial ^ m) =
          (a (l + 1) * (q.factorial ^ (m + 1))) * ((l + 1) * (m + 1)) := by
      rw [pow_succ]; ring
    have hch1 : r.choose (l + 1) * (l + 1) = r.choose l * (r - l) :=
      Nat.choose_succ_right_eq r l
    have hch2 : (N - r).choose (m + 1) * (m + 1) = (N - r).choose m * (s - l) := by
      have h := Nat.choose_succ_right_eq (N - r) m
      have hsub : N - r - m = s - l := by omega
      rwa [hsub] at h
    have hdesc :
        (q * (N - r) + 1).descFactorial (q * (m + 1)) =
          (q * (N - r) + 1).descFactorial (q * m) * (q * (s - l) + 1).descFactorial q := by
      rw [mul_add, mul_one, descFactorial_add_eq]
      have hsub : q * (N - r) + 1 - q * m = q * (s - l) + 1 := by
        have h1' : q * m + q * (s - l) = q * (N - r) := by
          rw [← mul_add]
          congr 1
          omega
        omega
      rw [hsub]
    rw [hL]
    change (a (l + 1) * (q.factorial ^ (m + 1))) * ((l + 1) * (m + 1)) = _
    have h1' : a (l + 1) * (q.factorial ^ (m + 1)) =
        r.choose (l + 1) * (N - r).choose (m + 1) *
          (q * (N - r) + 1).descFactorial (q * (m + 1)) := h1
    have h0' : a l * (q.factorial ^ m) =
        r.choose l * (N - r).choose m * (q * (N - r) + 1).descFactorial (q * m) := h0
    rw [h1', hdesc]
    calc
      r.choose (l + 1) * (N - r).choose (m + 1) *
          ((q * (N - r) + 1).descFactorial (q * m) * (q * (s - l) + 1).descFactorial q) *
          ((l + 1) * (m + 1))
          = (r.choose (l + 1) * (l + 1)) * ((N - r).choose (m + 1) * (m + 1)) *
              (q * (N - r) + 1).descFactorial (q * m) * (q * (s - l) + 1).descFactorial q := by ring
      _ = (r.choose l * (r - l)) * ((N - r).choose m * (s - l)) *
              (q * (N - r) + 1).descFactorial (q * m) * (q * (s - l) + 1).descFactorial q := by
            rw [hch1, hch2]
      _ = (r.choose l * (N - r).choose m * (q * (N - r) + 1).descFactorial (q * m)) *
              ((r - l) * (s - l) * (q * (s - l) + 1).descFactorial q) := by ring
      _ = (a l * (q.factorial ^ m)) *
              ((r - l) * (s - l) * (q * (s - l) + 1).descFactorial q) := by rw [← h0']
      _ = (a l * ((r - l) * (s - l) * (q * (s - l) + 1).descFactorial q)) *
              (q.factorial ^ m) := by ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.factorial_pos q) m) hmul

/-- Elementary real ratio bound for Appendix B (`arxiv_1.tex:899-904`):
`a(l + 1) * (N - s - r + 1) ≤ a(l) * (r * (2e)^{t - 1} * s^t)`. -/
theorem tPigeon_appendix_b_step_real {N t r s l : ℕ} (ht : 2 ≤ t) (hl : l < r) (hrs : r ≤ s)
    (hsr : s + r ≤ N) {τ : (tPigeonInst N t).PA} (hτ : τ ∈ tPigeonP N t r) :
    let k := N - s
    let a : ℕ → ℕ := fun j ↦
      (cfilter (tPigeonP N t k) fun κ ↦
        PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
        (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - j).card
    (a (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ) ≤
      (a l : ℝ) * ((r : ℝ) * (2 * Real.exp 1) ^ (t - 1) * (s : ℝ) ^ t) := by
  intro k a
  let q := t - 1
  have hq : 1 ≤ q := by omega
  have hs1 : 1 ≤ s := by omega
  have hstep := tPigeon_appendix_b_step_nat ht hl hrs hsr hτ
  have hstepR :
      (a (l + 1) : ℝ) * (((l + 1) * (k - (r - l) + 1) : ℕ) : ℝ) * (q.factorial : ℝ) =
        (a l : ℝ) * (((r - l) * (s - l) : ℕ) : ℝ) *
          (((q * (s - l) + 1).descFactorial q : ℕ) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hstep
    push_cast at this ⊢
    linarith
  have hdesc_le : ((q * (s - l) + 1).descFactorial q : ℝ) ≤ ((2 * s : ℝ) ^ q) * ((q : ℝ) ^ q) := by
    have h1 : (q * (s - l) + 1).descFactorial q ≤ (q * (s - l) + 1) ^ q :=
      Nat.descFactorial_le_pow _ _
    have h2 : q * (s - l) + 1 ≤ 2 * s * q := by
      have hle : q * (s - l) ≤ q * s := Nat.mul_le_mul_left q (Nat.sub_le s l)
      have hqs : 1 ≤ q * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h3 : (q * (s - l) + 1) ^ q ≤ (2 * s * q) ^ q := Nat.pow_le_pow_left h2 q
    have hnat : (q * (s - l) + 1).descFactorial q ≤ (2 * s * q) ^ q := h1.trans h3
    calc
      ((q * (s - l) + 1).descFactorial q : ℝ) ≤ ((2 * s * q : ℕ) : ℝ) ^ q := by exact_mod_cast hnat
      _ = ((2 * s : ℝ) ^ q) * ((q : ℝ) ^ q) := by push_cast; ring
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hexp_eq : (Real.exp 1) ^ q = Real.exp q := by
    rw [← Real.exp_nat_mul, mul_one]
  have hq_exp : ((q : ℝ) ^ q) / (q.factorial : ℝ) ≤ (Real.exp 1) ^ q := by
    rw [hexp_eq]
    exact pow_div_factorial_le_exp q
  have hden_ge : ((N - s - r + 1 : ℕ) : ℝ) ≤ (((l + 1) * (k - (r - l) + 1) : ℕ) : ℝ) := by
    have hnat : N - s - r + 1 ≤ (l + 1) * (k - (r - l) + 1) := by
      have h1 : N - s - r + 1 ≤ k - (r - l) + 1 := by omega
      have h2 : k - (r - l) + 1 ≤ (l + 1) * (k - (r - l) + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      exact h1.trans h2
    exact_mod_cast hnat
  have hnum_le : (((r - l) * (s - l) : ℕ) : ℝ) ≤ (r : ℝ) * (s : ℝ) := by
    have hnat : (r - l) * (s - l) ≤ r * s :=
      Nat.mul_le_mul (Nat.sub_le r l) (Nat.sub_le s l)
    exact_mod_cast hnat
  have hst : (s : ℝ) ^ q * (s : ℝ) = (s : ℝ) ^ t := by
    have htq : q + 1 = t := by omega
    rw [← pow_succ, htq]
  have hle1 :
      (a (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ) * (q.factorial : ℝ) ≤
        (a (l + 1) : ℝ) * (((l + 1) * (k - (r - l) + 1) : ℕ) : ℝ) * (q.factorial : ℝ) := by
    gcongr
  have hle2 :
      (a (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ) ≤
        ((a l : ℝ) * ((r : ℝ) * (s : ℝ)) * (((2 * s : ℝ) ^ q) * ((q : ℝ) ^ q))) /
          (q.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    calc
      (a (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ) * (q.factorial : ℝ)
          ≤ (a l : ℝ) * (((r - l) * (s - l) : ℕ) : ℝ) *
              (((q * (s - l) + 1).descFactorial q : ℕ) : ℝ) := hle1.trans hstepR.le
      _ ≤ (a l : ℝ) * ((r : ℝ) * (s : ℝ)) * (((2 * s : ℝ) ^ q) * ((q : ℝ) ^ q)) := by gcongr
  calc
    (a (l + 1) : ℝ) * ((N - s - r + 1 : ℕ) : ℝ)
        ≤ (a l : ℝ) * ((r : ℝ) * (s : ℝ) * (2 * (s : ℝ)) ^ q) *
            (((q : ℝ) ^ q) / (q.factorial : ℝ)) := by
          have : ((a l : ℝ) * ((r : ℝ) * (s : ℝ)) * (((2 * s : ℝ) ^ q) * ((q : ℝ) ^ q))) /
              (q.factorial : ℝ) =
            (a l : ℝ) * ((r : ℝ) * (s : ℝ) * (2 * (s : ℝ)) ^ q) *
              (((q : ℝ) ^ q) / (q.factorial : ℝ)) := by ring
          linarith
    _ ≤ (a l : ℝ) * ((r : ℝ) * (s : ℝ) * (2 * (s : ℝ)) ^ q) * (Real.exp 1) ^ q := by
          gcongr
    _ = (a l : ℝ) * ((r : ℝ) * (2 * Real.exp 1) ^ q * ((s : ℝ) ^ q * (s : ℝ))) := by
          rw [mul_pow, mul_pow]
          ring
    _ = (a l : ℝ) * ((r : ℝ) * (2 * Real.exp 1) ^ (t - 1) * (s : ℝ) ^ t) := by
          rw [hst]

/-! ### Condition (2d): Tiling Bound for `t-Pigeon` -/

/-- Condition (2d) for `t-Pigeon` (`arxiv_1.tex:737-748`). -/
theorem tPigeon_tiling_bound {N t r s : ℕ} (ht : 2 ≤ t) (hr1 : 1 ≤ r) (hrs : r + 1 ≤ s)
    (hsr : s + r ≤ N)
    (hη1 : ((r : ℝ) * (2 * Real.exp 1) ^ (t - 1) * (s : ℝ) ^ t) /
      ((N - s - r + 1 : ℕ) : ℝ) < 1)
    {T : Finset (tPigeonInst N t).PA} (hT : T ⊆ tPigeonP N t r) :
    let k := N - s
    let η : ℝ := ((r : ℝ) * (2 * Real.exp 1) ^ (t - 1) * (s : ℝ) ^ t) /
      ((N - s - r + 1 : ℕ) : ℝ)
    (1 - η) * ((cfilter (tPigeonP N t k) fun κ ↦
        ∃ τ ∈ T, PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ).card : ℝ) ≤
      ((cfilter (tPigeonP N t k) fun κ ↦
        ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
  classical
  intro k η
  -- Pick a canonical witness `τ₀ ∈ tPigeonP N t r` so we can use exact stratum cardinalities.
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ : (tPigeonInst N t).PA, τ ∈ tPigeonP N t r := by
    have hne : (tPigeonP N t r).Nonempty := by
      have hu := tPigeon_uniformExtension (N := N) (t := t) (k := r) ht (by omega)
      obtain ⟨_, hκ, _⟩ := hu
      exact hκ
    exact hne
  let aNat : ℕ → ℕ := fun l ↦
    (r.choose l * (N - r).choose (k - (r - l)) *
      ((t - 1) * (N - r) + 1).descFactorial ((t - 1) * (k - (r - l)))) /
      ((t - 1).factorial ^ (k - (r - l)))
  have ha_eq : ∀ {τ : (tPigeonInst N t).PA} (hτ : τ ∈ tPigeonP N t r) {l : ℕ} (hl : l ≤ r),
      (cfilter (tPigeonP N t k) fun κ ↦
        PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
        (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l).card = aNat l :=
    fun {_} hτ {_} hl ↦ tPigeon_stratum_card ht hl (by omega) hτ
  have ha_pos : ∀ {l : ℕ}, l ≤ r → 0 < aNat l := fun {l} hl ↦ by
    have hm := tPigeon_stratum_card_mul (k := k) (l := l) ht hl (by omega) hτ₀
    rw [ha_eq hτ₀ hl] at hm
    have hrhs_pos :
        0 < r.choose l * (N - r).choose (k - (r - l)) *
          ((t - 1) * (N - r) + 1).descFactorial ((t - 1) * (k - (r - l))) := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hl) (Nat.choose_pos (by omega))) ?_
      rw [Nat.descFactorial_pos]
      have : (t - 1) * (k - (r - l)) ≤ (t - 1) * (N - r) := Nat.mul_le_mul_left _ (by omega)
      omega
    by_contra h0
    have hzero : aNat l = 0 := by omega
    rw [hzero, zero_mul] at hm
    omega
  have ha0_pos : 0 < aNat 0 := ha_pos (Nat.zero_le r)
  have ha1_pos : 0 < aNat 1 := ha_pos hr1
  let totalNat : ℕ := ∑ l ∈ Finset.range (r + 1), aNat l
  let γ : ℝ := (totalNat : ℝ) / (aNat 0 : ℝ)
  have hγ_gt : 1 < γ := by
    have hsum_gt : aNat 0 < totalNat := by
      have hge : aNat 0 + aNat 1 ≤ totalNat := by
        have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp only [Finset.mem_range]; omega
        calc
          aNat 0 + aNat 1 = ∑ l ∈ ({0, 1} : Finset ℕ), aNat l := by simp
          _ ≤ totalNat := Finset.sum_le_sum_of_subset hsub
      omega
    exact (one_lt_div (Nat.cast_pos.mpr ha0_pos)).mpr (Nat.cast_lt.mpr hsum_gt)
  have hden_pos : (0 : ℝ) < ((N - s - r + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N - s - r + 1)
  have hγ_le : γ ≤ 1 / (1 - η) := by
    have hstep : ∀ l < r, (aNat (l + 1) : ℝ) ≤ η * (aNat l : ℝ) := fun l hl ↦ by
      have hst := tPigeon_appendix_b_step_real (l := l) ht hl (by omega) hsr hτ₀
      dsimp only at hst
      rw [ha_eq hτ₀ (by omega), ha_eq hτ₀ (by omega)] at hst
      rw [show η * (aNat l : ℝ) =
          ((aNat l : ℝ) * ((r : ℝ) * (2 * Real.exp 1) ^ (t - 1) * (s : ℝ) ^ t)) /
          ((N - s - r + 1 : ℕ) : ℝ) by simp only [η]; ring]
      exact (le_div_iff₀ hden_pos).mpr hst
    have hsum_le : (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - η) := by
      rw [Nat.cast_sum]
      exact geom_ratio_sum_le (Nat.cast_nonneg _) (by positivity) hη1 hstep
    have ha0R : (0 : ℝ) < (aNat 0 : ℝ) := Nat.cast_pos.mpr ha0_pos
    rw [show γ = (totalNat : ℝ) / (aNat 0 : ℝ) from rfl, div_le_iff₀ ha0R]
    calc
      (totalNat : ℝ) ≤ (aNat 0 : ℝ) / (1 - η) := hsum_le
      _ = 1 / (1 - η) * (aNat 0 : ℝ) := by ring
  have htile :
      ((cfilter (tPigeonP N t k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ).card : ℝ) ≤
        γ * ((cfilter (tPigeonP N t k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
    refine tiling_optimality hγ_gt ?_ ?_ ?_ hT
    · intro τ hτ x hx hxt
      have hτp := (mem_tPigeonP_iff.mp hτ).1
      have hτc := (mem_tPigeonP_iff.mp hτ).2
      exact tPigeon_exists_refine (m := k) ht hx hτp.isValid (by omega) (by omega) hxt
    · intro τ hτ
      have hτp := (mem_tPigeonP_iff.mp hτ).1
      have hτc := (mem_tPigeonP_iff.mp hτ).2
      have hV₀_eq :
          cfilter (tPigeonP N t k) (fun κ ↦ PartialAssignment.ExtendsPA κ τ) =
          cfilter (tPigeonP N t k) (fun κ ↦
            PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
              (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - 0) := by
        ext κ
        simp only [mem_cfilter, Nat.sub_zero]
        constructor
        · rintro ⟨hκ, hext⟩
          have hκp := (mem_tPigeonP_iff.mp hκ).1
          obtain ⟨x, hxHard, hxk⟩ := tPigeon_exists_hard_extends hκp.isValid
          have hsub : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles κ := fun h hh ↦ by
            obtain ⟨i, hi⟩ := mem_tPigeonUsedHoles_iff.mp hh
            exact mem_tPigeonUsedHoles_iff.mpr ⟨i, PartialAssignment.extendsPA_iff.mp hext i _ hi⟩
          refine ⟨hκ, PartialAssignment.consistentOn_iff.mpr
            ⟨x, hxHard, hxk, PartialAssignment.extends_of_extendsPA hxk hext⟩, ?_⟩
          rw [Finset.inter_eq_right.mpr hsub, hτc]
        · rintro ⟨hκ, hcons, hcard⟩
          have hκp := (mem_tPigeonP_iff.mp hκ).1
          have hsub : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles κ :=
            Finset.inter_eq_right.mp
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
          have hc := (tPigeon_consistentOn_iff hκp hτp).mp hcons
          refine ⟨hκ, PartialAssignment.extendsPA_iff.mpr fun i a hτi ↦ ?_⟩
          cases a with
          | none => exact False.elim (hτp.1 i hτi)
          | some h =>
            have hhτ : h ∈ tPigeonUsedHoles τ := mem_tPigeonUsedHoles_iff.mpr ⟨i, hτi⟩
            have hf := hc.2 h (Finset.mem_inter.mpr ⟨hsub hhτ, hhτ⟩)
            exact mem_tPigeonFiber_iff.mp (hf.symm ▸ mem_tPigeonFiber_iff.mpr hτi)
      have hcard_ext :
          (cfilter (tPigeonP N t k) fun κ ↦ PartialAssignment.ExtendsPA κ τ).card = aNat 0 := by
        rw [hV₀_eq]
        exact ha_eq hτ (Nat.zero_le r)
      have hcard_cons :
          (cfilter (tPigeonP N t k) fun κ ↦
            PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ).card = totalNat := by
        have hpart :
            cfilter (tPigeonP N t k) (fun κ ↦
              PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ) =
            (Finset.range (r + 1)).biUnion fun l ↦
              cfilter (tPigeonP N t k) fun κ ↦
                PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ ∧
                  (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card = r - l := by
          ext κ
          simp only [mem_cfilter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hκ, hcons⟩
            have hle : (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card ≤ r := by
              rw [← hτc]; exact Finset.card_le_card Finset.inter_subset_right
            exact ⟨r - (tPigeonUsedHoles κ ∩ tPigeonUsedHoles τ).card,
              by omega, hκ, hcons, by omega⟩
          · rintro ⟨_, _, hκ, hcons, _⟩
            exact ⟨hκ, hcons⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun l hl ↦
            ha_eq hτ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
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
      have hτp := (mem_tPigeonP_iff.mp hτ).1
      have hτc := (mem_tPigeonP_iff.mp hτ).2
      let V₀ : Finset { κ // κ ∈ tPigeonP N t k } :=
        cfilter Finset.univ fun κ ↦ PartialAssignment.ExtendsPA κ.val τ
      let Adj : { κ // κ ∈ tPigeonP N t k } → { κ // κ ∈ tPigeonP N t k } → Prop :=
        fun κ₁ κ₂ ↦ PartialAssignment.ConsistentOn (tPigeonHard N t) κ₁.val κ₂.val
      let Vk : Fin r → Finset { κ // κ ∈ tPigeonP N t k } := fun j ↦
        cfilter Finset.univ fun κ ↦
          PartialAssignment.ConsistentOn (tPigeonHard N t) κ.val τ ∧
            (tPigeonUsedHoles κ.val ∩ tPigeonUsedHoles τ).card = r - (j.val + 1)
      have hdeg₀ : ∀ j : Fin r, ∃ d : ℕ, ∀ v ∈ V₀,
          ((Vk j).filter fun w ↦ Adj v w).card = d := by
        intro j
        refine exists_const_deg_of_transitive fun v₁ hv₁ v₂ hv₂ ↦ ?_
        have hv₁_ext : PartialAssignment.ExtendsPA v₁.val τ := (mem_cfilter.mp hv₁).2
        have hv₂_ext : PartialAssignment.ExtendsPA v₂.val τ := (mem_cfilter.mp hv₂).2
        have hv₁p := (mem_tPigeonP_iff.mp v₁.property).1
        have hv₂p := (mem_tPigeonP_iff.mp v₂.property).1
        obtain ⟨x₁, hx₁, hxv₁⟩ := tPigeon_exists_hard_extends hv₁p.isValid
        obtain ⟨x₂, hx₂, hxv₂⟩ := tPigeon_exists_hard_extends hv₂p.isValid
        have hc₁ : PartialAssignment.ConsistentOn (tPigeonHard N t) v₁.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₁, hx₁, hxv₁, PartialAssignment.extends_of_extendsPA hxv₁ hv₁_ext⟩
        have hc₂ : PartialAssignment.ConsistentOn (tPigeonHard N t) v₂.val τ :=
          PartialAssignment.consistentOn_iff.mpr
            ⟨x₂, hx₂, hxv₂, PartialAssignment.extends_of_extendsPA hxv₂ hv₂_ext⟩
        have hsub₁ : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles v₁.val := fun h hh ↦ by
          obtain ⟨i, hi⟩ := mem_tPigeonUsedHoles_iff.mp hh
          exact mem_tPigeonUsedHoles_iff.mpr ⟨i, PartialAssignment.extendsPA_iff.mp hv₁_ext i _ hi⟩
        have hsub₂ : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles v₂.val := fun h hh ↦ by
          obtain ⟨i, hi⟩ := mem_tPigeonUsedHoles_iff.mp hh
          exact mem_tPigeonUsedHoles_iff.mpr ⟨i, PartialAssignment.extendsPA_iff.mp hv₂_ext i _ hi⟩
        have hl₁ : (tPigeonUsedHoles v₁.val ∩ tPigeonUsedHoles τ).card = r := by
          rw [Finset.inter_eq_right.mpr hsub₁, hτc]
        have hl₂ : (tPigeonUsedHoles v₂.val ∩ tPigeonUsedHoles τ).card = r := by
          rw [Finset.inter_eq_right.mpr hsub₂, hτc]
        obtain ⟨σ, π, hfix, hmap⟩ :=
          exists_stab_perm_tPigeon hτ v₁.property v₂.property hc₁ hc₂ hl₁ hl₂
        let e : { κ // κ ∈ tPigeonP N t k } ≃ { κ // κ ∈ tPigeonP N t k } :=
          Equiv.subtypeEquiv (tPigeonActPA σ π) fun κ ↦ (tPigeonActPA_mem_tPigeonP_iff σ π κ).symm
        refine ⟨e, fun u w ↦ tPigeonAct_consistentOn_iff σ π u.val w.val, fun w ↦ ?_,
          Subtype.ext hmap⟩
        simp only [Vk, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
        have hcons : PartialAssignment.ConsistentOn (tPigeonHard N t) (tPigeonActPA σ π w.val) τ ↔
            PartialAssignment.ConsistentOn (tPigeonHard N t) w.val τ := by
          conv_lhs => rw [← hfix]
          exact tPigeonAct_consistentOn_iff σ π w.val τ
        have hinter : (tPigeonUsedHoles (tPigeonActPA σ π w.val) ∩ tPigeonUsedHoles τ).card =
            (tPigeonUsedHoles w.val ∩ tPigeonUsedHoles τ).card := by
          have hτu : tPigeonUsedHoles τ = (tPigeonUsedHoles τ).map π.toEmbedding := by
            rw [← tPigeonActPA_usedHoles σ π τ, hfix]
          conv_lhs =>
            rw [tPigeonActPA_usedHoles σ π w.val, hτu, ← Finset.map_inter, Finset.card_map]
        rw [hcons, hinter]
      have hdeg₁ : ∀ j : Fin r, ∃ d : ℕ, 0 < d ∧ ∀ w ∈ Vk j,
          (V₀.filter fun v ↦ Adj w v).card = d := by
        intro j
        refine exists_pos_const_deg_of_transitive (fun w₁ hw₁ w₂ hw₂ ↦ ?_) (fun w hw ↦ ?_)
        · have hw₁' := (mem_cfilter.mp hw₁).2
          have hw₂' := (mem_cfilter.mp hw₂).2
          obtain ⟨σ, π, hfix, hmap⟩ := exists_stab_perm_tPigeon hτ
            w₁.property w₂.property hw₁'.1 hw₂'.1 hw₁'.2 hw₂'.2
          let e : { κ // κ ∈ tPigeonP N t k } ≃ { κ // κ ∈ tPigeonP N t k } :=
            Equiv.subtypeEquiv (tPigeonActPA σ π) fun κ ↦ (tPigeonActPA_mem_tPigeonP_iff σ π κ).symm
          refine ⟨e, fun u v ↦ tPigeonAct_consistentOn_iff σ π u.val v.val, fun v ↦ ?_,
            Subtype.ext hmap⟩
          simp only [V₀, e, mem_cfilter, Finset.mem_univ, true_and, Equiv.subtypeEquiv_apply]
          conv_lhs => rw [← hfix]
          exact tPigeonAct_extendsPA_iff σ π v.val τ
        · obtain ⟨x, hxHard, hxw, hxt⟩ :=
            PartialAssignment.consistentOn_iff.mp (mem_cfilter.mp hw).2.1
          obtain ⟨v, hvP₂, hvτ, hxv⟩ :=
            tPigeon_exists_refine (m := k) ht hxHard hτp.isValid (by omega) (by omega) hxt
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
        have hsub : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles κ.val := fun h hh ↦ by
          obtain ⟨i, hi⟩ := mem_tPigeonUsedHoles_iff.mp hh
          exact mem_tPigeonUsedHoles_iff.mpr ⟨i, PartialAssignment.extendsPA_iff.mp hext i _ hi⟩
        have hcard : (tPigeonUsedHoles κ.val ∩ tPigeonUsedHoles τ).card = r := by
          rw [Finset.inter_eq_right.mpr hsub, hτc]
        have hj' := (mem_cfilter.mp hj).2.2
        omega
      · intro j₁ j₂ hne
        rw [Finset.disjoint_left]
        intro κ h1 h2
        have hc1 := (mem_cfilter.mp h1).2.2
        have hc2 := (mem_cfilter.mp h2).2.2
        exact hne (Fin.ext (by omega))
      · intro w ⟨v, hv, hadj⟩
        have hv_ext : PartialAssignment.ExtendsPA v.val τ := (mem_cfilter.mp hv).2
        have hw_cons : PartialAssignment.ConsistentOn (tPigeonHard N t) w.val τ :=
          PartialAssignment.consistentOn_of_extendsPA
            (PartialAssignment.consistentOn_symm hadj) hv_ext
        have hle : (tPigeonUsedHoles w.val ∩ tPigeonUsedHoles τ).card ≤ r := by
          rw [← hτc]; exact Finset.card_le_card Finset.inter_subset_right
        by_cases hfull : (tPigeonUsedHoles w.val ∩ tPigeonUsedHoles τ).card = r
        · refine Or.inl (mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hsub : tPigeonUsedHoles τ ⊆ tPigeonUsedHoles w.val :=
            Finset.inter_eq_right.mp
              (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
          have hwp := (mem_tPigeonP_iff.mp w.property).1
          have hc := (tPigeon_consistentOn_iff hwp hτp).mp hw_cons
          rw [PartialAssignment.extendsPA_iff]
          intro i a hτi
          cases a with
          | none => exact False.elim (hτp.1 i hτi)
          | some h =>
            have hhτ : h ∈ tPigeonUsedHoles τ := mem_tPigeonUsedHoles_iff.mpr ⟨i, hτi⟩
            have hf := hc.2 h (Finset.mem_inter.mpr ⟨hsub hhτ, hhτ⟩)
            exact mem_tPigeonFiber_iff.mp (hf.symm ▸ mem_tPigeonFiber_iff.mpr hτi)
        · let j : Fin r := ⟨r - (tPigeonUsedHoles w.val ∩ tPigeonUsedHoles τ).card - 1, by omega⟩
          refine Or.inr ⟨j, mem_cfilter.mpr ⟨Finset.mem_univ _, hw_cons, ?_⟩⟩
          simp only [j]
          omega
  have h1η : 0 < 1 - η := sub_pos.mpr hη1
  have hle_div :
      ((cfilter (tPigeonP N t k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ConsistentOn (tPigeonHard N t) κ τ).card : ℝ) ≤
        (1 / (1 - η)) * ((cfilter (tPigeonP N t k) fun κ ↦
          ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) :=
    htile.trans (mul_le_mul_of_nonneg_right hγ_le (Nat.cast_nonneg _))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1η, mul_comm] at hle_div
  exact hle_div

end Papers.arxiv_2606_04697
