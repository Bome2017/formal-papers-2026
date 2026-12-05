module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06674.BooleanMatrix
public import Papers.arxiv_2601_06674.Skeleton

/-!
# Transient-State Separation Witnesses for Higher-Order Markov Chains

This module formalizes explicit Markov kernel witnesses illustrating the transient-state
remarks following Theorem 1 of C. Gallesco, C. T. Genovese Huss Oliveira, and D. Y. Takahashi,
*Reduction and classification of higher-order Markov chains* (`arXiv:2601.06674v2`).

## Main declarations

* `Papers.arxiv_2601_06674.exists_skeletonTransient_empty_and_reducedTransient_nonempty`:
  witness of a third-order binary Markov kernel whose skeleton matrix $\mathbb{M}$ has empty
  transient set while its reduced transition matrix $\mathbb{P}$ has transient states.
* `Papers.arxiv_2601_06674` transient-class separation witness
  (`exists_skeletonTransient_single_class_and_multiple_reducedTransient_classes`): witness of a
  second-order binary Markov kernel whose skeleton matrix $\mathbb{M}$ has a single transient
  communicating class while its reduced transition matrix $\mathbb{P}$ has three distinct
  communicating classes of transient states.

## Source correspondence

* `main.tex` (Section 2, transient-state remarks following
  Theorem 1, line 134):
  `Papers.arxiv_2601_06674.exists_skeletonTransient_empty_and_reducedTransient_nonempty` and
  `exists_skeletonTransient_single_class_and_multiple_reducedTransient_classes`.
-/

public section

namespace Papers.arxiv_2601_06674

open scoped ENNReal NNReal Matrix Papers.arxiv_2601_06674

private lemma boolCommunicatingClass_subset_boolTransientStates_of_escape
    {E : Type*} [Fintype E] [DecidableEq E] {B : Matrix E E BoolSemifield} {x y : E}
    (hstep : B x y = 1) (hnot : ¬ BoolReaches B y x) :
    boolCommunicatingClass B x ⊆ boolTransientStates B := by
  intro z hz
  rw [mem_boolTransientStates_iff]
  intro C hC hzC
  rw [mem_boolCommunicatingClass_iff, boolCommunicates_iff] at hz
  have hxC : x ∈ C := hC.mem_of_boolReaches hzC hz.2
  have hyC : y ∈ C := hC.mem_of_boolReaches hxC (boolReaches_of_eq_one hstep)
  exact hnot ((boolCommunicates_iff B y x).mp (hC.boolCommunicates_of_mem hyC hxC)).1

private lemma not_boolReaches_of_forall_step_eq_zero {E : Type*} [Fintype E] [DecidableEq E]
    {B : Matrix E E BoolSemifield} {x₀ : E} (hcol : ∀ w : E, B w x₀ = 0)
    {y : E} (hy : y ≠ x₀) : ¬ BoolReaches B y x₀ := by
  have hclosed : IsBoolClosedSet B {z : E | z ≠ x₀} := by
    rw [isBoolClosedSet_iff_one_step]
    intro w _ z hz
    rw [Set.mem_ofPred_eq, not_not] at hz
    exact hz ▸ hcol w
  exact fun h ↦ ((isBoolClosedSet_iff_forall_reaches B _).mp hclosed y hy x₀ h) rfl

private lemma lastCoord_binary_kernel_props {m : ℕ} (hm : 1 ≤ m) (q : Fin 2 → Fin 2 → ℝ)
    (hq_nn : ∀ b a, 0 ≤ q b a) (hq_sum : ∀ b, q b 0 + q b 1 = 1) :
    let p : (Fin m → Fin 2) → Fin 2 → ℝ := fun x a ↦ q (x ⟨m - 1, by omega⟩) a
    IsOrderMarkovKernel p ∧
      skeletonOrder p = 1 ∧
      (∀ v : Fin (skeletonOrder p) → Fin 2, v = (fun _ ↦ 0) ∨ v = (fun _ ↦ 1)) ∧
      ∀ b d : Fin 2, skeletonMatrix p (fun _ ↦ b) (fun _ ↦ d) = 1 ↔ 0 < q b d := by
  intro p
  have hp : IsOrderMarkovKernel p :=
    (isOrderMarkovKernel_def p).mpr ⟨fun x a ↦ hq_nn _ a, fun x ↦ by
      rw [Fin.sum_univ_two]; exact hq_sum _⟩
  have hK1 : skeletonOrder p = 1 := by
    rw [skeletonOrder_eq_one_iff hm hp.nonneg]
    intro x a
    rw [isSuffixDetermined_def]
    refine ⟨hm, ?_⟩
    have hconst : ∀ y : Fin (m - 1) → Fin 2,
        p (joinSuffix hm y (suffixWord hm x)) a = p x a := by
      intro y
      change q (joinSuffix hm y (suffixWord hm x) ⟨m - 1, by omega⟩) a =
        q (x ⟨m - 1, by omega⟩) a
      have hs := congrFun (suffixWord_joinSuffix hm y (suffixWord hm x)) ⟨0, by omega⟩
      rw [suffixWord_apply, suffixWord_apply] at hs
      have hidx : (⟨m - 1 + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := rfl
      rw [hidx] at hs
      rw [hs]
    rcases eq_or_lt_of_le (hp.nonneg x a) with h0 | hpos
    · exact Or.inl fun y ↦ (hconst y).trans h0.symm
    · exact Or.inr fun y ↦ (hconst y).symm ▸ hpos
  have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> simp
  have hu_dich : ∀ v : Fin (skeletonOrder p) → Fin 2, v = (fun _ ↦ 0) ∨ v = (fun _ ↦ 1) := by
    intro v
    have hidx : ∀ j : Fin (skeletonOrder p), j = ⟨0, by omega⟩ :=
      fun j ↦ Fin.ext (by dsimp; omega)
    rcases hfin2 (v ⟨0, by omega⟩) with hv0 | hv1
    · exact Or.inl (funext fun j ↦ by rw [hidx j, hv0])
    · exact Or.inr (funext fun j ↦ by rw [hidx j, hv1])
  have hM_iff : ∀ b d : Fin 2, skeletonMatrix p (fun _ ↦ b) (fun _ ↦ d) = 1 ↔ 0 < q b d := by
    intro b d
    let hKle : skeletonOrder p ≤ m := skeletonOrder_le_order p
    have hlast_join : ∀ y : Fin (m - skeletonOrder p) → Fin 2,
        joinSuffix hKle y (fun _ ↦ b) ⟨m - 1, by omega⟩ = b := by
      intro y
      have hs := congrFun (suffixWord_joinSuffix hKle y (fun _ ↦ b)) ⟨0, by omega⟩
      rw [suffixWord_apply] at hs
      have hidx : (⟨m - skeletonOrder p + 0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at hs
    rw [skeletonMatrix_eq_one_iff]
    constructor
    · rintro ⟨a, hsh, hall⟩
      have had : a = d := by
        have hl := congrFun hsh ⟨skeletonOrder p - 1, by omega⟩
        rwa [shiftAppend_apply_last (by omega : 1 ≤ skeletonOrder p)] at hl
      subst had
      have hpos := hall (fun _ ↦ 0)
      change 0 < q (joinSuffix hKle (fun _ ↦ 0) (fun _ ↦ b) ⟨m - 1, by omega⟩) a at hpos
      rwa [hlast_join] at hpos
    · intro hq_pos
      refine ⟨d, funext fun j ↦ ?_, fun y ↦ ?_⟩
      · have hj : j = ⟨skeletonOrder p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj, shiftAppend_apply_last (by omega : 1 ≤ skeletonOrder p)]
      · change 0 < q (joinSuffix hKle y (fun _ ↦ b) ⟨m - 1, by omega⟩) d
        rwa [hlast_join]
  exact ⟨hp, hK1, hu_dich, hM_iff⟩

/-- There exists a third-order binary Markov kernel `p` whose skeleton matrix has no transient
states (`boolTransientStates (skeletonMatrix p) = ∅`) while `boolSupport (reducedMatrix p)` has a
nonempty set of transient states. -/
theorem exists_skeletonTransient_empty_and_reducedTransient_nonempty :
    ∃ p : (Fin 3 → Fin 2) → Fin 2 → ℝ,
      IsOrderMarkovKernel p ∧
      boolTransientStates (skeletonMatrix p) = ∅ ∧
      (boolTransientStates (boolSupport (reducedMatrix p))).Nonempty := by
  let q : Fin 2 → Fin 2 → ℝ := fun b a ↦ if b = 0 then (if a = 0 then 0 else 1) else 1 / 2
  obtain ⟨hp, hK1, hu_dich, hM_iff⟩ := lastCoord_binary_kernel_props (m := 3) (by decide) q
    (fun b a ↦ by fin_cases b <;> fin_cases a <;> norm_num [q])
    (fun b ↦ by fin_cases b <;> norm_num [q])
  let p : (Fin 3 → Fin 2) → Fin 2 → ℝ := fun x a ↦ q (x 2) a
  let u₀ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 0
  let u₁ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 1
  have hM01 : skeletonMatrix p u₀ u₁ = 1 := (hM_iff 0 1).mpr (by norm_num [q])
  have hM10 : skeletonMatrix p u₁ u₀ = 1 := (hM_iff 1 0).mpr (by norm_num [q])
  have huniv_M : IsBoolClosedClass (skeletonMatrix p) Set.univ := by
    rw [isBoolClosedClass_def]
    refine ⟨⟨u₀, ?_⟩, ?_⟩
    · ext v
      simp only [Set.mem_univ, mem_boolCommunicatingClass_iff, boolCommunicates_iff, true_iff]
      rcases hu_dich v with rfl | rfl
      · exact ⟨BoolReaches.refl u₀, BoolReaches.refl u₀⟩
      · exact ⟨boolReaches_of_eq_one hM01, boolReaches_of_eq_one hM10⟩
    · rw [isBoolClosedSet_def]
      exact fun _ _ _ _ j hj ↦ absurd (Set.mem_univ j) hj
  have hM_trans : boolTransientStates (skeletonMatrix p) = ∅ := by
    ext v
    rw [mem_boolTransientStates_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact ⟨Set.univ, huniv_M, Set.mem_univ v⟩
  let x₀₀₀ : Fin 3 → Fin 2 := fun _ ↦ 0
  let x₀₀₁ : Fin 3 → Fin 2 := shiftAppend x₀₀₀ 1
  let B := boolSupport (reducedMatrix p)
  have hstep_001 : B x₀₀₀ x₀₀₁ = 1 := by
    rw [boolSupport_eq_one_iff, reducedMatrix_shiftAppend (by decide : 1 ≤ 3)]
    norm_num [p, q, x₀₀₀]
  have hcol_000 : ∀ w : Fin 3 → Fin 2, B w x₀₀₀ = 0 := by
    intro w
    by_contra hne
    have hone := (boolSupport_eq_one_iff _ _ _).mp (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    obtain ⟨a, hsh, hpa⟩ := (reducedMatrix_pos_iff (by decide : 1 ≤ 3) hp.nonneg w x₀₀₀).mp hone
    have ha0 : a = 0 := by
      have hl := congrFun hsh ⟨3 - 1, by decide⟩
      rwa [shiftAppend_apply_last (by decide : 1 ≤ 3)] at hl
    have hw2 : w 2 = 0 := by
      have h1 := congrFun hsh 1
      rwa [shiftAppend_apply_lt w a 1 (by decide)] at h1
    subst ha0
    norm_num [p, q, hw2] at hpa
  have hne_001 : x₀₀₁ ≠ x₀₀₀ := fun h ↦ by
    have hl := congrFun h ⟨3 - 1, by decide⟩
    dsimp only [x₀₀₁] at hl
    rw [shiftAppend_apply_last (by decide : 1 ≤ 3)] at hl
    norm_num [x₀₀₀] at hl
  exact ⟨p, hp, hM_trans, x₀₀₀,
    boolCommunicatingClass_subset_boolTransientStates_of_escape hstep_001
      (not_boolReaches_of_forall_step_eq_zero hcol_000 hne_001)
      (self_mem_boolCommunicatingClass B x₀₀₀)⟩

/-- There exists a second-order binary Markov kernel `p` for which
`boolTransientStates (skeletonMatrix p)` is nonempty and forms a single communicating class of
`skeletonMatrix p`, whereas `boolSupport (reducedMatrix p)` has three pairwise distinct
communicating classes contained in `boolTransientStates (boolSupport (reducedMatrix p))`. -/
theorem exists_skeletonTransient_single_class_and_multiple_reducedTransient_classes :
    ∃ p : (Fin 2 → Fin 2) → Fin 2 → ℝ,
      IsOrderMarkovKernel p ∧
      (boolTransientStates (skeletonMatrix p)).Nonempty ∧
      (∃ u : Fin (skeletonOrder p) → Fin 2,
        boolTransientStates (skeletonMatrix p) =
          boolCommunicatingClass (skeletonMatrix p) u) ∧
      ∃ x₁ x₂ x₃ : Fin 2 → Fin 2,
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₁ ⊆
          boolTransientStates (boolSupport (reducedMatrix p)) ∧
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₂ ⊆
          boolTransientStates (boolSupport (reducedMatrix p)) ∧
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₃ ⊆
          boolTransientStates (boolSupport (reducedMatrix p)) ∧
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₁ ≠
          boolCommunicatingClass (boolSupport (reducedMatrix p)) x₂ ∧
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₁ ≠
          boolCommunicatingClass (boolSupport (reducedMatrix p)) x₃ ∧
        boolCommunicatingClass (boolSupport (reducedMatrix p)) x₂ ≠
          boolCommunicatingClass (boolSupport (reducedMatrix p)) x₃ := by
  let q : Fin 2 → Fin 2 → ℝ := fun b a ↦ if b = 0 then (if a = 0 then 1 else 0) else 1 / 2
  let hm2 : 1 ≤ 2 := by decide
  let p : (Fin 2 → Fin 2) → Fin 2 → ℝ := fun x a ↦ q (x ⟨2 - 1, by omega⟩) a
  have hprops := lastCoord_binary_kernel_props hm2 q
    (fun b a ↦ by fin_cases b <;> fin_cases a <;> norm_num [q])
    (fun b ↦ by fin_cases b <;> norm_num [q])
  have hp : IsOrderMarkovKernel p := hprops.1
  have hK1 : skeletonOrder p = 1 := hprops.2.1
  let u₀ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 0
  let u₁ : Fin (skeletonOrder p) → Fin 2 := fun _ ↦ 1
  have hu_dich : ∀ v : Fin (skeletonOrder p) → Fin 2, v = u₀ ∨ v = u₁ := hprops.2.2.1
  have hM_iff : ∀ b d : Fin 2, skeletonMatrix p (fun _ ↦ b) (fun _ ↦ d) = 1 ↔ 0 < q b d :=
    hprops.2.2.2
  have hu₀_ne_u₁ : u₀ ≠ u₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    norm_num [u₀, u₁] at h0
  have hM01 : skeletonMatrix p u₀ u₁ = 0 :=
    BoolSemifield.ne_one_iff_eq_zero.mp (mt (hM_iff 0 1).mp (by norm_num [q]))
  have hM10 : skeletonMatrix p u₁ u₀ = 1 := (hM_iff 1 0).mpr (by norm_num [q])
  have hCu₀_closed_set : IsBoolClosedSet (skeletonMatrix p) {u₀} := by
    rw [isBoolClosedSet_iff_one_step]
    intro v hv w hw
    rw [Set.mem_singleton_iff] at hv hw
    subst hv
    rcases hu_dich w with rfl | rfl
    · exact absurd rfl hw
    · exact hM01
  have hnot_01 : ¬ BoolReaches (skeletonMatrix p) u₀ u₁ := fun h ↦
    hu₀_ne_u₁ (Set.mem_singleton_iff.mp <|
      (isBoolClosedSet_iff_forall_reaches (skeletonMatrix p) _).mp hCu₀_closed_set u₀ rfl u₁ h).symm
  have hCu₀_class : IsBoolClosedClass (skeletonMatrix p) {u₀} := by
    rw [isBoolClosedClass_def]
    refine ⟨⟨u₀, ?_⟩, hCu₀_closed_set⟩
    ext v
    rcases hu_dich v with rfl | rfl
    · simp
    · rw [Set.mem_singleton_iff, mem_boolCommunicatingClass_iff, boolCommunicates_iff]
      exact ⟨fun h ↦ absurd h.symm hu₀_ne_u₁, fun ⟨h, _⟩ ↦ absurd h hnot_01⟩
  have hM_trans_eq : boolTransientStates (skeletonMatrix p) = {u₁} := by
    ext v
    rcases hu_dich v with rfl | rfl
    · rw [Set.mem_singleton_iff, mem_boolTransientStates_iff]
      exact ⟨fun h ↦ absurd rfl (h {u₀} hCu₀_class), fun h ↦ absurd h hu₀_ne_u₁⟩
    · rw [Set.mem_singleton_iff]
      exact ⟨fun _ ↦ rfl, fun _ ↦
        boolCommunicatingClass_subset_boolTransientStates_of_escape hM10 hnot_01
          (self_mem_boolCommunicatingClass (skeletonMatrix p) u₁)⟩
  have hCu₁_comm : boolCommunicatingClass (skeletonMatrix p) u₁ = {u₁} := by
    ext v
    rcases hu_dich v with rfl | rfl
    · rw [Set.mem_singleton_iff, mem_boolCommunicatingClass_iff, boolCommunicates_iff]
      exact ⟨fun ⟨_, h⟩ ↦ absurd h hnot_01, fun h ↦ absurd h hu₀_ne_u₁⟩
    · simp
  let x₀₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let x₀₁ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
  let x₁₀ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 1 else 0
  let x₁₁ : Fin 2 → Fin 2 := fun _ ↦ 1
  let B := boolSupport (reducedMatrix p)
  have hstep_B : ∀ y z : Fin 2 → Fin 2,
      B y z = 1 ↔ y 1 = z 0 ∧ (y 1 = 0 → z 1 = 0) := by
    intro y z
    rw [boolSupport_eq_one_iff, reducedMatrix_pos_iff (by decide : 1 ≤ 2) hp.nonneg]
    constructor
    · rintro ⟨a, rfl, hpa⟩
      have h0 : shiftAppend y a 0 = y 1 := shiftAppend_apply_lt y a 0 (by decide)
      have h1 : shiftAppend y a 1 = a := shiftAppend_apply_last (by decide : 1 ≤ 2) y a
      refine ⟨h0.symm, fun hy1 ↦ ?_⟩
      rw [h1]
      by_contra ha_ne
      have ha1 : a = 1 := by fin_cases a <;> simp_all
      subst ha1
      norm_num [p, q, hy1] at hpa
    · rintro ⟨hyz0, himp⟩
      refine ⟨z 1, funext fun j ↦ ?_, ?_⟩
      · fin_cases j
        · exact (shiftAppend_apply_lt y (z 1) 0 (by decide)).trans hyz0
        · exact shiftAppend_apply_last (by decide : 1 ≤ 2) y (z 1)
      · by_cases hy1 : y 1 = 0
        · norm_num [p, q, hy1, himp hy1]
        · norm_num [p, q, hy1]
  have hB_01_10 : B x₀₁ x₁₀ = 1 := (hstep_B x₀₁ x₁₀).mpr ⟨rfl, by simp [x₀₁]⟩
  have hB_10_00 : B x₁₀ x₀₀ = 1 := (hstep_B x₁₀ x₀₀).mpr ⟨rfl, fun _ ↦ rfl⟩
  have hB_11_10 : B x₁₁ x₁₀ = 1 := (hstep_B x₁₁ x₁₀).mpr ⟨rfl, by simp [x₁₁]⟩
  have hcol_01 : ∀ w : Fin 2 → Fin 2, B w x₀₁ = 0 := by
    intro w
    by_contra hne
    have h := (hstep_B w x₀₁).mp (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    have hx01 : x₀₁ 1 = 0 := h.2 h.1
    norm_num [x₀₁] at hx01
  have hz_eq_00 : ∀ {y z : Fin 2 → Fin 2}, y 1 = 0 → B y z ≠ 0 → z = x₀₀ := by
    intro y z hy1 hne
    have h := (hstep_B y z).mp (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    funext j
    fin_cases j
    · exact h.1.symm.trans hy1
    · exact h.2 hy1
  have h00_closed : IsBoolClosedSet B {x₀₀} := (isBoolClosedSet_iff_one_step B _).mpr
    fun _ hy _ hz ↦ by_contra fun hne ↦ hz (hz_eq_00 (Set.mem_singleton_iff.mp hy ▸ rfl) hne)
  have h10_closed : IsBoolClosedSet B {x₀₀, x₁₀} := (isBoolClosedSet_iff_one_step B _).mpr
    fun y hy _ hz ↦ by_contra fun hne ↦
      hz (Or.inl (hz_eq_00 (by rcases hy with rfl | rfl <;> rfl) hne))
  have hnot_10_01 : ¬ BoolReaches B x₁₀ x₀₁ := not_boolReaches_of_forall_step_eq_zero hcol_01
    (fun h ↦ by have h0 := congrFun h 0; norm_num [x₁₀, x₀₁] at h0)
  have hnot_11_01 : ¬ BoolReaches B x₁₁ x₀₁ := not_boolReaches_of_forall_step_eq_zero hcol_01
    (fun h ↦ by have h0 := congrFun h 0; norm_num [x₁₁, x₀₁] at h0)
  have hnot_00_10 : ¬ BoolReaches B x₀₀ x₁₀ := fun h ↦ by
    have h0 := congrFun (Set.mem_singleton_iff.mp <|
      (isBoolClosedSet_iff_forall_reaches B _).mp h00_closed x₀₀ rfl x₁₀ h) 0
    norm_num [x₁₀, x₀₀] at h0
  have hnot_10_11 : ¬ BoolReaches B x₁₀ x₁₁ := fun h ↦ by
    rcases (isBoolClosedSet_iff_forall_reaches B _).mp h10_closed x₁₀ (Or.inr rfl) x₁₁ h with
      hEq | hEq
    · have h0 := congrFun hEq 0; norm_num [x₁₁, x₀₀] at h0
    · have h1 := congrFun hEq 1; norm_num [x₁₁, x₁₀] at h1
  refine ⟨p, hp, hM_trans_eq ▸ Set.singleton_nonempty u₁,
    ⟨u₁, hM_trans_eq.trans hCu₁_comm.symm⟩, x₀₁, x₁₀, x₁₁,
    boolCommunicatingClass_subset_boolTransientStates_of_escape hB_01_10 hnot_10_01,
    boolCommunicatingClass_subset_boolTransientStates_of_escape hB_10_00 hnot_00_10,
    boolCommunicatingClass_subset_boolTransientStates_of_escape hB_11_10 hnot_10_11,
    fun h ↦ hnot_10_01
      ((boolCommunicates_iff B x₀₁ x₁₀).mp ((boolCommunicatingClass_eq_iff B x₀₁ x₁₀).mp h)).2,
    fun h ↦ hnot_11_01
      ((boolCommunicates_iff B x₀₁ x₁₁).mp ((boolCommunicatingClass_eq_iff B x₀₁ x₁₁).mp h)).2,
    fun h ↦ hnot_10_11
      ((boolCommunicates_iff B x₁₀ x₁₁).mp ((boolCommunicatingClass_eq_iff B x₁₀ x₁₁).mp h)).1⟩

end Papers.arxiv_2601_06674
