module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08706.CounterexampleStageSpec

import Mathlib.Tactic.Linarith

/-!
# Counterexample Sets `B_CE`, `C_CE` and Modular Classifications

Defines the `4`-lacunary basis component `B_CE = Set.range b_CE` and companion set `C_CE`
for the counterexample refuting literal Lemma 1 (`\label{lem1}`, missing cofinality
in `(4)(a)`) of `arXiv:2609.08706`, under standard Lean axioms, and proves lacunarity,
disjointness, stage-interval partitioning, and all modular classifications modulo `39`,
`48001`, and `R_k`.

## Main declarations

* `Papers.arxiv_2609_08706.b_CE`, `Papers.arxiv_2609_08706.B_CE`,
  `Papers.arxiv_2609_08706.C_CE`.
* `Papers.arxiv_2609_08706.b_CE_strictMono`, `Papers.arxiv_2609_08706.b_CE_lacunary`,
  `Papers.arxiv_2609_08706.B_CE_4lt`, `Papers.arxiv_2609_08706.mem_B_CE_cases`,
  `Papers.arxiv_2609_08706.B_CE_C_CE_disjoint`, `Papers.arxiv_2609_08706.cStar_mem_C_CE`,
  `Papers.arxiv_2609_08706.exists_stage_interval`.
* `Papers.arxiv_2609_08706.B_CE_isBaseBRes`, `Papers.arxiv_2609_08706.B_CE_isFixBRes`,
  `Papers.arxiv_2609_08706.C_CE_isBaseCRes`, `Papers.arxiv_2609_08706.C_CE_isFixCRes`,
  `Papers.arxiv_2609_08706.A_CE_isBaseARes`, `Papers.arxiv_2609_08706.A_CE_isFixARes`,
  `Papers.arxiv_2609_08706.B_CE_modR_cases`, `Papers.arxiv_2609_08706.C_CE_modR_cases`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`, `arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_08706

/-! ### 1. Definitions of `b_CE`, `B_CE`, and `C_CE` -/

section CounterexampleSets

/-- Enumerating sequence `b_CE : ℕ → ℕ` reading `((stageState (n + 1)).allB)[n]`. -/
noncomputable def b_CE (n : ℕ) : ℕ :=
  ((stageState (n + 1)).allB)[n]'(by
    have h := stageState_allB_length_ge (n + 1)
    omega)

/-- The `4`-lacunary basis subset `B_CE = Set.range b_CE`. -/
noncomputable def B_CE : Set ℕ :=
  Set.range b_CE

/-- The companion set `C_CE` for the literal Lemma 1 counterexample. -/
def C_CE : Set ℕ :=
  {c : ℕ | c ∉ B_CE ∧ (stageEntry 0).T ≤ c ∧
    ((∃ r : ℕ, c = (stageEntry r).cStar) ∨
     (isBaseRC c ∧ c % 48001 ≤ 5000 ∧
       (∀ r : ℕ, (stageEntry r).T ≤ c → c < (stageEntry r).U → c % 48001 ≤ 4982) ∧
       (∀ r : ℕ, (stageEntry r).U ≤ c → isStageRC_R (stageEntry r).S c)))}

/-- Definitional unfolding of `b_CE`. -/
theorem b_CE_def (n : ℕ) :
    b_CE n = ((stageState (n + 1)).allB)[n]'(by
      have h := stageState_allB_length_ge (n + 1)
      omega) := by
  exact rfl

/-- Definitional unfolding `B_CE = Set.range b_CE`. -/
theorem B_CE_def : B_CE = Set.range b_CE := by
  exact rfl

/-- Exact membership characterization of `C_CE`. -/
theorem mem_C_CE_iff {c : ℕ} :
    c ∈ C_CE ↔ c ∉ B_CE ∧ (stageEntry 0).T ≤ c ∧
      ((∃ r : ℕ, c = (stageEntry r).cStar) ∨
       (isBaseRC c ∧ c % 48001 ≤ 5000 ∧
         (∀ r : ℕ, (stageEntry r).T ≤ c → c < (stageEntry r).U → c % 48001 ≤ 4982) ∧
         (∀ r : ℕ, (stageEntry r).U ≤ c → isStageRC_R (stageEntry r).S c))) := by
  exact Iff.rfl

/-- Initial value `b_CE 0 = 19`. -/
theorem b_CE_zero : b_CE 0 = 19 := by
  have hpref := stageState_allB_prefix (by decide : 0 ≤ 1) 0 (by simp [stageState_zero])
  dsimp only [b_CE]
  rw [hpref]
  rfl

/-- Second term `b_CE 1 = 85`. -/
theorem b_CE_one : b_CE 1 = 85 := by
  have hpref := stageState_allB_prefix (by decide : 0 ≤ 2) 1 (by simp [stageState_zero])
  dsimp only [b_CE]
  rw [hpref]
  rfl

/-- `4`-lacunarity `4 * b_CE i < b_CE (i + 1)` for all `i : ℕ`. -/
theorem b_CE_lacunary (i : ℕ) : 4 * b_CE i < b_CE (i + 1) := by
  have hlen : i + 1 + 1 < (stageState (i + 2)).allB.length := by
    have h := stageState_allB_length_ge (i + 2)
    omega
  have hi_len : i < (stageState (i + 1)).allB.length := by
    have h := stageState_allB_length_ge (i + 1)
    omega
  have h1 := stageState_allB_prefix (by omega : i + 1 ≤ i + 2) i hi_len
  have h2 : ((stageState (i + 2)).allB)[i + 1]'(by omega) = b_CE (i + 1) := rfl
  have hbi : b_CE i = ((stageState (i + 2)).allB)[i]'(by omega) := h1.symm
  rw [hbi, ← h2]
  exact List.isChain_iff_getElem.mp (stageStateInv (i + 2)).allB_chain i (by omega)

/-- Strict monotonicity of `b_CE`. -/
theorem b_CE_strictMono : StrictMono b_CE :=
  strictMono_nat_of_lt_succ fun i ↦ by
    have h := b_CE_lacunary i
    omega

/-- Any two ordered elements `x < y` in `B_CE` satisfy `4 * x < y`. -/
theorem B_CE_4lt {x y : ℕ} (hx : x ∈ B_CE) (hy : y ∈ B_CE) (hxy : x < y) :
    4 * x < y := by
  rcases hx with ⟨i, rfl⟩
  rcases hy with ⟨j, rfl⟩
  have hij : i < j := b_CE_strictMono.lt_iff_lt.mp hxy
  have hlen : j < (stageState (j + 1)).allB.length := by
    have h := stageState_allB_length_ge (j + 1)
    omega
  have hi_len : i < (stageState (i + 1)).allB.length := by
    have h := stageState_allB_length_ge (i + 1)
    omega
  have hbi : b_CE i = ((stageState (j + 1)).allB)[i]'(by omega) :=
    (stageState_allB_prefix (by omega : i + 1 ≤ j + 1) i hi_len).symm
  have hbj : b_CE j = ((stageState (j + 1)).allB)[j]'hlen := rfl
  rw [hbi, hbj]
  exact isChain_4lt_rel (stageStateInv (j + 1)).allB_chain
    (List.getElem_mem _) (List.getElem_mem _) (by rwa [← hbi, ← hbj])

/-- Every term `b_CE i` satisfies `19 ≤ b_CE i`. -/
theorem b_CE_ge_19 (i : ℕ) : 19 ≤ b_CE i := by
  rw [← b_CE_zero]
  exact b_CE_strictMono.monotone (Nat.zero_le i)

/-- Every element of `B_CE` is at least `19`. -/
theorem B_CE_ge_19 {x : ℕ} (hx : x ∈ B_CE) : 19 ≤ x := by
  rcases hx with ⟨i, rfl⟩
  exact b_CE_ge_19 i

/-- Membership in `B_CE` via stage prefixes `(stageState r).allB`. -/
theorem mem_B_CE_iff {x : ℕ} : x ∈ B_CE ↔ ∃ r : ℕ, x ∈ (stageState r).allB := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i + 1, List.getElem_mem _⟩
  · rintro ⟨r, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i, ?_⟩
    dsimp only [b_CE]
    rcases le_total r (i + 1) with hle | hle
    · exact stageState_allB_prefix hle i hi
    · exact (stageState_allB_prefix hle i (by
        have h := stageState_allB_length_ge (i + 1)
        omega)).symm

/-- Case characterization of `x ∈ B_CE` (`19`, `85`, or in some `stageBBlock r`). -/
theorem mem_B_CE_cases {x : ℕ} :
    x ∈ B_CE ↔ x = 19 ∨ x = 85 ∨ ∃ r : ℕ, x ∈ stageBBlock r := by
  rw [mem_B_CE_iff]
  constructor
  · rintro ⟨r, hx⟩
    rcases (mem_stageState_allB_iff r x).mp hx with rfl | rfl | ⟨j, _, hj⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨j, hj⟩)
  · rintro (rfl | rfl | ⟨r, hx⟩)
    · exact ⟨0, by simp [stageState_zero]⟩
    · exact ⟨0, by simp [stageState_zero]⟩
    · exact ⟨r + 1, (mem_stageState_allB_iff (r + 1) x).mpr
        (Or.inr (Or.inr ⟨r, Nat.lt_succ_self r, hx⟩))⟩

/-- Disjointness of `B_CE` and `C_CE`. -/
theorem B_CE_C_CE_disjoint : Disjoint B_CE C_CE :=
  Set.disjoint_left.mpr fun _ hx hc ↦ hc.1 hx

/-- Every element of `C_CE` is at least `(stageEntry 0).T`. -/
theorem C_CE_ge_T0 {c : ℕ} (hc : c ∈ C_CE) : (stageEntry 0).T ≤ c :=
  hc.2.1

/-- Every stage special element `(stageEntry r).cStar` belongs to `C_CE`. -/
theorem cStar_mem_C_CE (r : ℕ) : (stageEntry r).cStar ∈ C_CE := by
  have sp := stageEntry_spec r
  refine ⟨?_, ?_, Or.inl ⟨r, rfl⟩⟩
  · intro hx
    rw [mem_B_CE_iff] at hx
    obtain ⟨s, hxs⟩ := hx
    let m := max s (r + 1)
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxs
    have hxm : (stageEntry r).cStar ∈ (stageState m).allB := by
      rw [← hkeq, ← stageState_allB_prefix (le_max_left s (r + 1)) k hk]
      exact List.getElem_mem _
    have hrm : r < m := lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right s (r + 1))
    have hc_bnd := (stageStateInv m).cStar_bounds r hrm
    rcases (stageStateInv m).cStar_gap r hrm _ hxm with hle | hge
    · omega
    · omega
  · by_cases hr0 : r = 0
    · subst hr0
      exact sp.T_le_U.trans (by have := sp.cStar_ge; omega)
    · have h0r : (stageEntry 0).T ≤ (stageEntry r).T := by
        have h := stageEntry_U_le_T_of_lt (Nat.pos_of_ne_zero hr0)
        have h0 := (stageEntry_spec 0).T_le_U
        omega
      exact h0r.trans (sp.T_le_U.trans (by have := sp.cStar_ge; omega))

end CounterexampleSets

/-! ### 2. Stage Intervals and Bounds on `B_CE` -/

section StageBounds

/-- Strict monotonicity step `(stageEntry r).T < (stageEntry (r + 1)).T`. -/
theorem stageEntry_T_lt_next (r : ℕ) : (stageEntry r).T < (stageEntry (r + 1)).T :=
  lt_of_le_of_lt (stageEntry_spec r).T_le_U (stageEntry_U_lt_next_T r)

/-- Lower thresholds dominate stage index: `r ≤ (stageEntry r).T`. -/
theorem stageEntry_T_ge_self (r : ℕ) : r ≤ (stageEntry r).T := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hlt := stageEntry_T_lt_next r
    omega

/-- Strict monotonicity of stage lower thresholds `r ↦ (stageEntry r).T`. -/
theorem stageEntry_T_strictMono : StrictMono (fun r ↦ (stageEntry r).T) :=
  strictMono_nat_of_lt_succ stageEntry_T_lt_next

/-- Partition of `[(stageEntry 0).T, ∞)` into stage `T`-intervals `[(stageEntry r).T, T_{r+1})`. -/
theorem exists_stage_interval {n : ℕ} (hn : (stageEntry 0).T ≤ n) :
    ∃ r : ℕ, (stageEntry r).T ≤ n ∧ n < (stageEntry (r + 1)).T := by
  have hex : ∃ k : ℕ, n < (stageEntry (k + 1)).T := ⟨n, by
    have := stageEntry_T_ge_self (n + 1)
    omega⟩
  classical
  let r := Nat.find hex
  have hr : n < (stageEntry (r + 1)).T := Nat.find_spec hex
  refine ⟨r, ?_, hr⟩
  rcases hr_eq : r with _ | r'
  · exact hn
  · by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show r' < Nat.find hex by dsimp only [r] at hr_eq; omega) hlt

/-- Every element of an earlier block `stageBBlock j` (`j < r`) satisfies `100 * x ≤ T_r`. -/
theorem stageBBlock_lt_T_of_lt {j r x : ℕ} (hjr : j < r) (hx : x ∈ stageBBlock j) :
    100 * x ≤ (stageEntry r).T := by
  have hx_lt_U : x ≤ (stageState (j + 1)).lastB :=
    ((stageEntry_spec j).seg_bounds x hx).2
  have hlast_le_T : 100 * (stageState (j + 1)).lastB ≤ (stageEntry (j + 1)).T :=
    (stageEntry_spec (j + 1)).T_lastB
  have hT_le : (stageEntry (j + 1)).T ≤ (stageEntry r).T :=
    stageEntry_T_strictMono.monotone hjr
  omega

/-- Every element of a later block `stageBBlock j` (`r < j`) satisfies `T_{r+1} ≤ x`. -/
theorem stageBBlock_ge_T_of_gt {j r x : ℕ} (hrj : r < j) (hx : x ∈ stageBBlock j) :
    (stageEntry (r + 1)).T ≤ x := by
  have h1 := ((stageEntry_spec j).seg_bounds x hx).1
  have h2 : (stageEntry (r + 1)).T ≤ (stageEntry j).T :=
    stageEntry_T_strictMono.monotone hrj
  omega

/-- Every element of `B_CE` avoids the open gap `((stageEntry r).g2, (stageEntry r).bStar)`. -/
theorem B_CE_cStar_gap (r : ℕ) {x : ℕ} (hx : x ∈ B_CE) :
    x ≤ (stageEntry r).g2 ∨ (stageEntry r).bStar ≤ x := by
  rw [mem_B_CE_iff] at hx
  obtain ⟨s, hxs⟩ := hx
  let m := max s (r + 1)
  have hxm : x ∈ (stageState m).allB := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxs
    rw [← stageState_allB_prefix (le_max_left s (r + 1)) k hk]
    exact List.getElem_mem _
  exact (stageStateInv m).cStar_gap r (lt_of_lt_of_le (Nat.lt_succ_self r) (le_max_right s (r + 1)))
    x hxm

/-- Every element of `B_CE` satisfies either `100 * x ≤ (stageEntry r).U` or `g2_r ≤ x`. -/
theorem B_CE_preB_or_g2_gap (r : ℕ) {x : ℕ} (hx : x ∈ B_CE) :
    100 * x ≤ (stageEntry r).U ∨ (stageEntry r).g2 ≤ x := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨j, hxj⟩
  · left
    have hu := (stageEntry_spec r).U_two20
    omega
  · left
    have hu := (stageEntry_spec r).U_two20
    omega
  · rcases lt_trichotomy j r with hjr | hj_eq | hrj
    · left
      have h1 := stageBBlock_lt_T_of_lt hjr hxj
      have h2 := (stageEntry_spec r).T_le_U
      omega
    · rw [hj_eq, stageBBlock_def] at hxj
      rcases List.mem_append.mp hxj with hx_pg | hx_mid
      · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
        · exact Or.inl ((stageEntry_spec r).preB_props x hx_pre).2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
          rcases hx_gb with rfl | rfl
          · exact Or.inr le_rfl
          · right
            have h1 := (stageEntry_spec r).cStar_eq
            have h2 := (stageEntry_spec r).bStar_ge
            omega
      · right
        have h1 := ((stageEntry_spec r).midB_props x hx_mid).1
        have h2 := (stageEntry_spec r).cStar_eq
        have h3 := (stageEntry_spec r).bStar_ge
        omega
    · right
      have h1 := stageBBlock_ge_T_of_gt hrj hxj
      have h2 : (stageEntry r).bStar ≤ (stageState (r + 1)).lastB :=
        ((stageStateInv (r + 1)).cStar_bounds r (Nat.lt_succ_self r)).2.2.2.2.1
      have h3 : 100 * (stageState (r + 1)).lastB ≤ (stageEntry (r + 1)).T :=
        (stageEntry_spec (r + 1)).T_lastB
      have h4 := (stageEntry_spec r).cStar_eq
      have h5 := (stageEntry_spec r).bStar_ge
      omega

end StageBounds

/-! ### 3. Modular Classifications Modulo `39`, `48001`, and `R_k` -/

section ModularClassification

private lemma isBaseBRes_of_isBaseRG {x : ℕ} (hx : isBaseRG x) : isBaseBRes x := by
  rw [isBaseBRes_iff]
  exact Or.inl hx

private lemma isFixBRes_of_isFixRG {x : ℕ} (hx : isFixRG x) : isFixBRes x := by
  rw [isFixBRes_iff]
  exact Or.inl hx

/-- Every element of `B_CE` satisfies `isBaseBRes` modulo `39`. -/
theorem B_CE_isBaseBRes {x : ℕ} (hx : x ∈ B_CE) : isBaseBRes x := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · rw [isBaseBRes_iff]; left; rw [isBaseRG_iff]; simp
  · rw [isBaseBRes_iff]; right; left; decide
  · have sp := stageEntry_spec r
    rw [stageBBlock_def] at hxr
    rcases List.mem_append.mp hxr with hx_pg | hx_mid
    · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
      · exact isBaseBRes_of_isBaseRG (sp.preB_props x hx_pre).2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
        rcases hx_gb with rfl | rfl
        · rw [isBaseBRes_iff]; right; right; left; exact sp.g2_mod39
        · rw [isBaseBRes_iff]; right; right; right; exact sp.bStar_mod39
    · exact isBaseBRes_of_isBaseRG (sp.midB_props x hx_mid).2.1

/-- Every element of `B_CE` satisfies `isFixBRes` modulo `48001`. -/
theorem B_CE_isFixBRes {x : ℕ} (hx : x ∈ B_CE) : isFixBRes x := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · rw [isFixBRes_iff]; right; right; right; right; right; left; rfl
  · rw [isFixBRes_iff]; right; right; right; right; right; right; rfl
  · have sp := stageEntry_spec r
    rw [stageBBlock_def] at hxr
    rcases List.mem_append.mp hxr with hx_pg | hx_mid
    · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
      · rcases (sp.preB_props x hx_pre).2.2.2 with ⟨hfix, _⟩ | ⟨hgex, _⟩
        · exact isFixBRes_of_isFixRG hfix
        · rw [isFixBRes_iff]; right; left; exact hgex
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
        rcases hx_gb with rfl | rfl
        · rw [isFixBRes_iff]; right; right; right; left; exact sp.g2_mod48
        · rw [isFixBRes_iff]; right; right; left; exact sp.bStar_mod48
    · rcases (sp.midB_props x hx_mid).2.2 with ⟨h0, _⟩ | ⟨_, _, h40, _, _⟩
      · rw [isFixBRes_iff]; left; rw [isFixRG_iff, h0]; left; rfl
      · rw [isFixBRes_iff]; right; right; right; right; left; exact h40

/-- Every element of `C_CE` satisfies `isBaseCRes` modulo `39`. -/
theorem C_CE_isBaseCRes {c : ℕ} (hc : c ∈ C_CE) : isBaseCRes c := by
  rw [isBaseCRes_iff]
  rcases hc.2.2 with ⟨r, rfl⟩ | ⟨hrc, _⟩
  · right; exact (stageEntry_spec r).cStar_mod39
  · exact Or.inl hrc

/-- Every element of `C_CE` satisfies `isFixCRes` modulo `48001`. -/
theorem C_CE_isFixCRes {c : ℕ} (hc : c ∈ C_CE) : isFixCRes c := by
  rw [isFixCRes_iff]
  rcases hc.2.2 with ⟨r, rfl⟩ | ⟨_, h48, _⟩
  · right; exact (stageEntry_spec r).cStar_mod48
  · exact Or.inl (by rw [isFixRC_iff]; exact h48)

/-- Every element of `B_CE ∪ C_CE` satisfies `isBaseARes` modulo `39`. -/
theorem A_CE_isBaseARes {x : ℕ} (hx : x ∈ B_CE ∪ C_CE) : isBaseARes x := by
  rw [isBaseARes_iff]
  exact hx.elim (fun hb ↦ Or.inl (B_CE_isBaseBRes hb)) (fun hc ↦ Or.inr (C_CE_isBaseCRes hc))

/-- Every element of `B_CE ∪ C_CE` satisfies `isFixARes` modulo `48001`. -/
theorem A_CE_isFixARes {x : ℕ} (hx : x ∈ B_CE ∪ C_CE) : isFixARes x := by
  rw [isFixARes_iff]
  exact hx.elim (fun hb ↦ Or.inl (B_CE_isFixBRes hb)) (fun hc ↦ Or.inr (C_CE_isFixCRes hc))

/-- The unique element of `B_CE` congruent to `7` modulo `39` is `85`. -/
theorem B_CE_mod39_7_eq_85 {x : ℕ} (hx : x ∈ B_CE) (hm : x % 39 = 7) : x = 85 := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · contradiction
  · rfl
  · exfalso
    have sp := stageEntry_spec r
    rw [stageBBlock_def] at hxr
    rcases List.mem_append.mp hxr with hx_pg | hx_mid
    · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
      · have hrg := (sp.preB_props x hx_pre).2.2.1
        rw [isBaseRG_iff, hm] at hrg
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
        rcases hx_gb with rfl | rfl
        · have := sp.g2_mod39; omega
        · have := sp.bStar_mod39; omega
    · have hrg := (sp.midB_props x hx_mid).2.1
      rw [isBaseRG_iff, hm] at hrg
      omega

/-- Any `x ∈ B_CE` with `x % 39 = 15` equals `(stageEntry r).g2` for some stage `r`. -/
theorem B_CE_mod39_15_eq_g2 {x : ℕ} (hx : x ∈ B_CE) (hm : x % 39 = 15) :
    ∃ r : ℕ, x = (stageEntry r).g2 := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · contradiction
  · contradiction
  · have sp := stageEntry_spec r
    rw [stageBBlock_def] at hxr
    rcases List.mem_append.mp hxr with hx_pg | hx_mid
    · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
      · exfalso
        have hrg := (sp.preB_props x hx_pre).2.2.1
        rw [isBaseRG_iff, hm] at hrg
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
        rcases hx_gb with rfl | rfl
        · exact ⟨r, rfl⟩
        · exfalso; have := sp.bStar_mod39; omega
    · exfalso
      have hrg := (sp.midB_props x hx_mid).2.1
      rw [isBaseRG_iff, hm] at hrg
      omega

/-- Any `x ∈ B_CE` with `x % 48001 = 6017` lies in `(stageEntry r).preB` for some stage `r`. -/
theorem B_CE_mod48_6017_eq_preB {x : ℕ} (hx : x ∈ B_CE) (hm : x % 48001 = 6017) :
    ∃ r : ℕ, x ∈ (stageEntry r).preB := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · contradiction
  · contradiction
  · have sp := stageEntry_spec r
    rw [stageBBlock_def] at hxr
    rcases List.mem_append.mp hxr with hx_pg | hx_mid
    · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
      · exact ⟨r, hx_pre⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
        rcases hx_gb with rfl | rfl
        · exfalso; have := sp.g2_mod48; omega
        · exfalso; have := sp.bStar_mod48; omega
    · exfalso
      rcases (sp.midB_props x hx_mid).2.2 with ⟨h0, _⟩ | ⟨_, _, h40, _, _⟩ <;> omega

/-- Any `c ∈ C_CE` with `c % 48001 = 39851` equals `(stageEntry r).cStar` for some stage `r`. -/
theorem C_CE_mod48_39851_eq_cStar {c : ℕ} (hc : c ∈ C_CE) (hm : c % 48001 = 39851) :
    ∃ r : ℕ, c = (stageEntry r).cStar := by
  rcases hc.2.2 with ⟨r, rfl⟩ | ⟨_, h48, _⟩
  · exact ⟨r, rfl⟩
  · exfalso; omega

/-- Modulo `(stageEntry k).R`, every `x ∈ B_CE` is either `< S_k / 10` or satisfies `isStageB_R`. -/
theorem B_CE_modR_cases (k : ℕ) {x : ℕ} (hx : x ∈ B_CE) :
    x % (stageEntry k).R < (stageEntry k).S / 10 ∨ isStageB_R (stageEntry k).S x := by
  have spk := stageEntry_spec k
  have hT := spk.T_1000
  have hS100T := spk.S_100T
  have hRk := spk.R_eq
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨r, hxr⟩
  · left
    have hlt : 19 < (stageEntry k).S / 10 := by omega
    rwa [Nat.mod_eq_of_lt (by omega)]
  · left
    have hlt : 85 < (stageEntry k).S / 10 := by omega
    rwa [Nat.mod_eq_of_lt (by omega)]
  · rcases lt_trichotomy r k with hrk | hrk_eq | hkr
    · left
      have h100x := stageBBlock_lt_T_of_lt hrk hxr
      have hlt : x < (stageEntry k).S / 10 := by omega
      rwa [Nat.mod_eq_of_lt (by omega)]
    · right
      rw [isStageB_R_iff, ← hRk]
      rw [hrk_eq, stageBBlock_def] at hxr
      rcases List.mem_append.mp hxr with hx_pg | hx_mid
      · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
        · rcases (spk.preB_props x hx_pre).2.2.2 with ⟨_, hk⟩ | ⟨_, hk⟩
          · rcases hk k le_rfl with hrg | hgex
            · exact Or.inl hrg
            · exact Or.inr (Or.inl hgex)
          · exact Or.inl (hk k le_rfl)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
          rcases hx_gb with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr spk.g2_modR))
          · exact Or.inr (Or.inr (Or.inl spk.bStar_modR))
      · rcases (spk.midB_props x hx_mid).2.2 with ⟨_, hk⟩ | ⟨a, _, _, ha, hne⟩
        · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, hk k le_rfl]; left; rfl)
        · by_cases hka : k = a
          · subst hka
            exact Or.inl (by
              rw [isStageRG_R_iff, ← hRk, ha]; right; right; right; right; right; right; rfl)
          · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, hne k le_rfl hka]; left; rfl)
    · right
      rw [isStageB_R_iff, ← hRk]
      have spr := stageEntry_spec r
      rw [stageBBlock_def] at hxr
      rcases List.mem_append.mp hxr with hx_pg | hx_mid
      · rcases List.mem_append.mp hx_pg with hx_pre | hx_gb
        · rcases (spr.preB_props x hx_pre).2.2.2 with ⟨_, hk⟩ | ⟨_, hk⟩
          · rcases hk k (le_of_lt hkr) with hrg | hgex
            · exact Or.inl hrg
            · exact Or.inr (Or.inl hgex)
          · exact Or.inl (hk k (le_of_lt hkr))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_gb
          rcases hx_gb with rfl | rfl
          · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, spr.g2_modR_lt k hkr]; left; rfl)
          · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, spr.bStar_modR_lt k hkr]; left; rfl)
      · rcases (spr.midB_props x hx_mid).2.2 with ⟨_, hk⟩ | ⟨a, _, _, ha, hne⟩
        · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, hk k (le_of_lt hkr)]; left; rfl)
        · by_cases hka : k = a
          · subst hka
            exact Or.inl (by
              rw [isStageRG_R_iff, ← hRk, ha]; right; right; right; right; right; right; rfl)
          · exact Or.inl (by rw [isStageRG_R_iff, ← hRk, hne k (le_of_lt hkr) hka]; left; rfl)

/-- Every `c ∈ C_CE` either lies in the transition band `[T_k, U_k)` with `c % 48001 ≤ 4982` or
satisfies `isStageC_R` modulo `(stageEntry k).R`. -/
theorem C_CE_modR_cases (k : ℕ) {c : ℕ} (hc : c ∈ C_CE) :
    ((stageEntry k).T ≤ c ∧ c < (stageEntry k).U ∧ c % 48001 ≤ 4982) ∨
      isStageC_R (stageEntry k).S c := by
  have spk := stageEntry_spec k
  have hS100T := spk.S_100T
  have hS100 := spk.S_100
  have hRk := spk.R_eq
  rcases hc.2.2 with ⟨r, rfl⟩ | ⟨_, _, htrans, hge⟩
  · right
    rw [isStageC_R_iff, ← hRk]
    rcases lt_trichotomy r k with hrk | hrk_eq | hkr
    · have h1 := (stageEntry_spec r).bStar_ge
      have h2 : (stageEntry r).bStar ≤ (stageState (r + 1)).lastB :=
        (stageStateInv (r + 1)).cStar_bounds r (Nat.lt_succ_self r) |>.2.2.2.2.1
      have h3 : (stageState (r + 1)).lastB ≤ (stageEntry k).T := by
        have h4 := (stageEntry_spec (r + 1)).T_lastB
        have h5 : (stageEntry (r + 1)).T ≤ (stageEntry k).T :=
          stageEntry_T_strictMono.monotone hrk
        omega
      have hc_lt : (stageEntry r).cStar < 5 * (stageEntry k).S := by omega
      exact Or.inl (by rw [isStageRC_R_iff, Nat.mod_eq_of_lt (by omega)]; exact le_of_lt hc_lt)
    · rw [hrk_eq]
      exact Or.inr spk.cStar_modR
    · have hm := (stageEntry_spec r).cStar_modR_lt k hkr
      exact Or.inl (by rw [isStageRC_R_iff, ← hRk, hm]; omega)
  · by_cases hTk : c < (stageEntry k).T
    · right
      rw [isStageC_R_iff]
      have hc_le : c ≤ 5 * (stageEntry k).S := by omega
      exact Or.inl (by rw [isStageRC_R_iff, Nat.mod_eq_of_lt (by omega)]; exact hc_le)
    · by_cases hUk : c < (stageEntry k).U
      · exact Or.inl ⟨by omega, hUk, htrans k (by omega) hUk⟩
      · right
        rw [isStageC_R_iff]
        exact Or.inl (hge k (by omega))

end ModularClassification

end Papers.arxiv_2609_08706

end
