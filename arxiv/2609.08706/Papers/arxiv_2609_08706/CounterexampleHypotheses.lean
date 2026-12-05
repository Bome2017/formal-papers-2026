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

public import Papers.arxiv_2609_08706.CounterexampleStageProps
public import Papers.arxiv_2609_08706.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verification of Literal Erdős–Nathanson Hypotheses for `B_CE` and `C_CE`

Verifies that `(B_CE, C_CE, b_CE, 1 / 10)` satisfies all hypotheses `ErdosNathansonHypotheses`
of literal Lemma 1 (`\label{lem1}`, `Chenyang20260908.tex:122–169`, `arXiv:2609.08706`) for
`h = 3`, under standard Lean axioms, supporting the counterexample
`exists_counterexample_erdos_nathanson`.

## Main declarations

* `Papers.arxiv_2609_08706.B_CE_C_CE_r_tendsto`: `disjointRepCount 3 B_CE C_CE n → ∞`.
* `Papers.arxiv_2609_08706.B_CE_C_CE_basis`:
  `(B_CE ∪ C_CE).IsAsymptoticBasisOfOrder 3`.
* `Papers.arxiv_2609_08706.B_CE_C_CE_cond3`: verification of condition `(3)` for `C_CE`.
* `Papers.arxiv_2609_08706.B_CE_C_CE_cond4`: verification of condition `(4)` for `B_CE`.
* `Papers.arxiv_2609_08706.erdosNathansonHypotheses_CE`:
  full instance `ErdosNathansonHypotheses 3 B_CE C_CE b_CE (1 / 10)`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`, `arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes` for the cofinality omission in Lemma 1 (`line 149`).
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Elementary Congruence and `Fin 3` Helpers -/

section Helpers

private lemma crt_mod_of_dvd {Q x y m : ℕ} (hm : m ∣ Q) (hxy : x % Q = y % Q) :
    x % m = y % m := by
  rw [← Nat.mod_mod_of_dvd x hm, hxy, Nat.mod_mod_of_dvd y hm]

private lemma mod_eq_of_add2_mod_eq {m a b c a' b' c' : ℕ} (hm : 0 < m)
    (hc' : c' < m) (ha : a % m = a' % m) (hb : b % m = b' % m)
    (hsum : (a + b + c) % m = (a' + b' + c') % m) :
    c % m = c' := by
  set x := (a + b) % m
  have hab : (a + b) % m = (a' + b') % m := by
    rw [Nat.add_mod, ha, hb, ← Nat.add_mod]
  have hx1 : (a + b + c) % m = (x + c % m) % m := by
    rw [Nat.add_mod (a + b) c m]
  have hx2 : (a' + b' + c') % m = (x + c') % m := by
    rw [Nat.add_mod (a' + b') c' m, ← hab, Nat.mod_eq_of_lt hc']
  have heq : (x + c % m) % m = (x + c') % m := by rw [← hx1, hsum, hx2]
  have hx_lt : x < m := Nat.mod_lt _ hm
  have hc_lt : c % m < m := Nat.mod_lt _ hm
  have hd1 := Nat.div_add_mod (x + c % m) m
  have hd2 := Nat.div_add_mod (x + c') m
  have hq1 : (x + c % m) / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hq2 : (x + c') / m < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  rcases Nat.eq_zero_or_pos ((x + c % m) / m) with hq1z | hq1p
  · rcases Nat.eq_zero_or_pos ((x + c') / m) with hq2z | hq2p
    · rw [hq1z] at hd1; rw [hq2z] at hd2; simp only [mul_zero, zero_add] at hd1 hd2; omega
    · have hq2e : (x + c') / m = 1 := by omega
      rw [hq1z] at hd1; rw [hq2e] at hd2; simp only [mul_zero, zero_add, mul_one] at hd1 hd2; omega
  · have hq1e : (x + c % m) / m = 1 := by omega
    rcases Nat.eq_zero_or_pos ((x + c') / m) with hq2z | hq2p
    · rw [hq1e] at hd1; rw [hq2z] at hd2; simp only [mul_zero, zero_add, mul_one] at hd1 hd2; omega
    · have hq2e : (x + c') / m = 1 := by omega
      rw [hq1e] at hd1; rw [hq2e] at hd2; simp only [mul_one] at hd1 hd2; omega

private lemma uniqueCSummandSet_of_mod39_29 {w : ℕ} (hw : w ∈ 3 • (B_CE ∪ C_CE))
    (hmod : w % 39 = 29) :
    w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE := by
  refine ⟨hw, fun a ha hasum i j hij hiC hjC ↦ ?_⟩
  have hsum : a 0 + a 1 + a 2 = w := by
    simpa [Fin.sum_univ_three] using hasum
  have hiC' := C_CE_isBaseCRes hiC
  have hjC' := C_CE_isBaseCRes hjC
  fin_cases i <;> fin_cases j <;> dsimp only at hij hiC' hjC' ⊢
  · exact absurd rfl hij
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 2))
      (by change (a 0 + a 1 + a 2) % 39 = 29; rw [hsum, hmod]) ⟨hiC', hjC'⟩
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 1))
      (by change (a 0 + a 2 + a 1) % 39 = 29; rw [show a 0 + a 2 + a 1 = w by omega, hmod])
      ⟨hiC', hjC'⟩
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 2))
      (by change (a 1 + a 0 + a 2) % 39 = 29; rw [show a 1 + a 0 + a 2 = w by omega, hmod])
      ⟨hiC', hjC'⟩
  · exact absurd rfl hij
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 0))
      (by change (a 1 + a 2 + a 0) % 39 = 29; rw [show a 1 + a 2 + a 0 = w by omega, hmod])
      ⟨hiC', hjC'⟩
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 1))
      (by change (a 2 + a 0 + a 1) % 39 = 29; rw [show a 2 + a 0 + a 1 = w by omega, hmod])
      ⟨hiC', hjC'⟩
  · exact baseA_sum_eq_29_atMostOneC (A_CE_isBaseARes (ha 0))
      (by change (a 2 + a 1 + a 0) % 39 = 29; rw [show a 2 + a 1 + a 0 = w by omega, hmod])
      ⟨hiC', hjC'⟩
  · exact absurd rfl hij

private lemma mem_nsmul_three_of_sum {S : Set ℕ} {x y z w : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hsum : x + y + z = w) :
    w ∈ 3 • S := by
  refine Set.mem_nsmul_iff_fin.mpr ⟨![x, y, z], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [hx, hy, hz]
  · rw [Fin.sum_univ_three]
    simpa [add_assoc] using (by omega : x + y + z = w)

/-- Strict monotonicity step `(stageEntry r).U < (stageEntry (r + 1)).U`. -/
theorem stageEntry_U_lt_next (r : ℕ) : (stageEntry r).U < (stageEntry (r + 1)).U :=
  lt_of_lt_of_le (stageEntry_U_lt_next_T r) (stageEntry_spec (r + 1)).T_le_U

/-- Strict monotonicity of stage thresholds `r ↦ (stageEntry r).U`. -/
theorem stageEntry_U_strictMono : StrictMono (fun r ↦ (stageEntry r).U) :=
  strictMono_nat_of_lt_succ stageEntry_U_lt_next

/-- Stage upper thresholds dominate stage index: `r ≤ (stageEntry r).U`. -/
theorem stageEntry_U_ge_self (r : ℕ) : r ≤ (stageEntry r).U := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hlt := stageEntry_U_lt_next r
    omega

/-- Partition of `[(stageEntry 0).U, ∞)` into stage `U`-intervals `[(stageEntry s).U, U_{s+1})`. -/
theorem exists_stage_U_interval {n : ℕ} (hn : (stageEntry 0).U ≤ n) :
    ∃ s : ℕ, (stageEntry s).U ≤ n ∧ n < (stageEntry (s + 1)).U := by
  have hex : ∃ k : ℕ, n < (stageEntry (k + 1)).U := ⟨n, by
    have := stageEntry_U_ge_self (n + 1)
    omega⟩
  classical
  let s := Nat.find hex
  have hs : n < (stageEntry (s + 1)).U := Nat.find_spec hex
  refine ⟨s, ?_, hs⟩
  rcases hs_eq : s with _ | s'
  · exact hn
  · by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show s' < Nat.find hex by dsimp only [s] at hs_eq; omega) hlt

/-- Every element of `(stageEntry r).preB` belongs to `B_CE`. -/
theorem stageEntry_preB_mem_B_CE {r x : ℕ} (hx : x ∈ (stageEntry r).preB) : x ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inr (Or.inr ⟨r, by
    rw [stageBBlock_def]
    exact List.mem_append_left _ (List.mem_append_left _ hx)⟩))

/-- Every element of `(stageEntry r).midB` belongs to `B_CE`. -/
theorem stageEntry_midB_mem_B_CE {r x : ℕ} (hx : x ∈ (stageEntry r).midB) : x ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inr (Or.inr ⟨r, by
    rw [stageBBlock_def]
    exact List.mem_append_right _ hx⟩))

/-- Every stage element `(stageEntry r).g2` belongs to `B_CE`. -/
theorem stageEntry_g2_mem_B_CE (r : ℕ) : (stageEntry r).g2 ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inr (Or.inr ⟨r, by
    rw [stageBBlock_def]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩))

/-- Every stage special element `(stageEntry r).bStar` belongs to `B_CE`. -/
theorem stageEntry_bStar_mem_B_CE (r : ℕ) : (stageEntry r).bStar ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inr (Or.inr ⟨r, by
    rw [stageBBlock_def]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))⟩))

/-- Membership `19 ∈ B_CE`. -/
theorem mem_B_CE_nineteen : (19 : ℕ) ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inl rfl)

/-- Membership `85 ∈ B_CE`. -/
theorem mem_B_CE_eightyfive : (85 : ℕ) ∈ B_CE :=
  mem_B_CE_cases.mpr (Or.inr (Or.inl rfl))

private lemma T0_mul_400_lt_U (s : ℕ) : 400 * (stageEntry 0).T < (stageEntry s).U := by
  have hs := stageEntry_spec s
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hs.seg_nonempty.2.1
  have hpx := hs.preB_props x hx
  have hT0s : (stageEntry 0).T ≤ (stageEntry s).T :=
    stageEntry_T_strictMono.monotone (Nat.zero_le s)
  omega

private lemma stage_Q_lt_midB {r g : ℕ} (hg : g ∈ (stageEntry r).midB) :
    (stageEntry r).Q < g := by
  have sp := stageEntry_spec r
  have hmg := (sp.midB_props g hg).1
  have hb := sp.bStar_ge
  have hc := sp.cStar_ge
  have hQ_sq := sp.U_Q_sq
  have hQ_pos := sp.Q_pos
  have h1 : (stageEntry r).Q ≤ (1000 * (stageEntry r).Q) ^ 2 := by
    have : (stageEntry r).Q ≤ 1000 * (stageEntry r).Q := by omega
    nlinarith
  omega

end Helpers

/-! ### 2. Unbounded Disjoint Representations (`r(n) → ∞`) and Asymptotic Basis -/

section DisjointRepsAndBasis

private lemma disjointRepCount_ge_of_U_interval {s n : ℕ}
    (hlo : (stageEntry s).U ≤ n) (hhi : n < (stageEntry (s + 1)).U) :
    s + 9 ≤ disjointRepCount 3 B_CE C_CE n := by
  classical
  have sp := stageEntry_spec s
  have ih := stageStateInv (s + 1)
  have hQprev_prod : (stageEntry s).Q =
      39 * 48001 * ((stageState (s + 1)).entries.map StageEntry.R).prod := by
    rw [← stageState_Qprev_succ s, ih.Qprev_eq, ih.Pprod_eq]
  obtain ⟨r₁, r₂, c₀, _, _, hc₀39, hr₁, hr₂, hc₀, hsum39⟩ := base_exists_two_RG_add_RC n
  obtain ⟨f₁, f₂, c₄₈, _, _, hc₄₈_lt, hf₁, hf₂, hc₄₈, hsum48⟩ := fix_two_RG_add_RCTrans n
  have hR_ex : ∀ j : ℕ, ∃ a b c : ℕ,
      a < (stageEntry j).R ∧ b < (stageEntry j).R ∧ c < (stageEntry j).R ∧
      isStageRG_R (stageEntry j).S a ∧ isStageRG_R (stageEntry j).S b ∧
      isStageRC_R (stageEntry j).S c ∧
      (a + b + c) % (stageEntry j).R = n % (stageEntry j).R := fun j ↦ by
    have spj := stageEntry_spec j
    obtain ⟨a, ha, b, hb, c, hc, hrest⟩ := stageR_two_RG_add_RC spj.S_100 n
    rw [← spj.R_eq] at ha hb hc hrest
    exact ⟨a, b, c, ha, hb, hc, hrest⟩
  let aR : ℕ → ℕ := fun j ↦ (hR_ex j).choose
  let bR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose
  let cR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose_spec.choose
  have haR_prop : ∀ j, aR j < (stageEntry j).R ∧ bR j < (stageEntry j).R ∧
      cR j < (stageEntry j).R ∧ isStageRG_R (stageEntry j).S (aR j) ∧
      isStageRG_R (stageEntry j).S (bR j) ∧ isStageRC_R (stageEntry j).S (cR j) ∧
      (aR j + bR j + cR j) % (stageEntry j).R = n % (stageEntry j).R :=
    fun j ↦ (hR_ex j).choose_spec.choose_spec.choose_spec
  let g₁Res := crtStageQ (stageState (s + 1)).entries r₁ f₁ aR
  let g₂Res := crtStageQ (stageState (s + 1)).entries r₂ f₂ bR
  have hg₁_spec := crtStageQ_spec hQprev_prod ih.co r₁ f₁ aR
  have hg₂_spec := crtStageQ_spec hQprev_prod ih.co r₂ f₂ bR
  have hg₁_valid : isBaseRG g₁Res ∧
      ((isFixRG g₁Res ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S g₁Res ∨
          g₁Res % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
       (g₁Res % 48001 = 6017 ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S g₁Res)) := by
    refine ⟨isBaseRG_of_modEq hg₁_spec.2.1 hr₁,
      Or.inl ⟨isFixRG_of_modEq hg₁_spec.2.2.1 hf₁, fun j hj ↦ Or.inl ?_⟩⟩
    have hm := hg₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj)] at hm
    exact isStageRG_R_of_modEq ((stageEntry_spec j).R_eq ▸ hm) (haR_prop j).2.2.2.1
  have hg₂_valid : isBaseRG g₂Res ∧
      ((isFixRG g₂Res ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S g₂Res ∨
          g₂Res % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
       (g₂Res % 48001 = 6017 ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S g₂Res)) := by
    refine ⟨isBaseRG_of_modEq hg₂_spec.2.1 hr₂,
      Or.inl ⟨isFixRG_of_modEq hg₂_spec.2.2.1 hf₂, fun j hj ↦ Or.inl ?_⟩⟩
    have hm := hg₂_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj)] at hm
    exact isStageRG_R_of_modEq ((stageEntry_spec j).R_eq ▸ hm) (haR_prop j).2.2.2.2.1
  obtain ⟨sub₁, hlen₁, hsub₁, hch₁⟩ := sp.preB_find g₁Res hg₁_valid.1 hg₁_valid.2
  obtain ⟨sub₂, hlen₂, hsub₂, hch₂⟩ := sp.preB_find g₂Res hg₂_valid.1 hg₂_valid.2
  have hpw₁ : sub₁.Pairwise (· < ·) := pairwise_of_isChain_4lt hch₁
  have hpw₂ : sub₂.Pairwise (· < ·) := pairwise_of_isChain_4lt hch₂
  let u : ℕ → ℕ := fun k ↦ if hk : k < s + 10 then
    (if g₁Res % (stageEntry s).Q = g₂Res % (stageEntry s).Q then
      sub₁[2 * k]'(hlen₁ ▸ by omega) else sub₁[k]'(hlen₁ ▸ by omega)) else 0
  let v : ℕ → ℕ := fun k ↦ if hk : k < s + 10 then
    (if g₁Res % (stageEntry s).Q = g₂Res % (stageEntry s).Q then
      sub₁[2 * k + 1]'(hlen₁ ▸ by omega) else sub₂[k]'(hlen₂ ▸ by omega)) else 0
  have hu_eq : ∀ k (hk : k < s + 10), u k =
      if g₁Res % (stageEntry s).Q = g₂Res % (stageEntry s).Q then
        sub₁[2 * k]'(hlen₁ ▸ by omega) else sub₁[k]'(hlen₁ ▸ by omega) := fun k hk ↦ by
    dsimp only [u]; split_ifs <;> rfl
  have hv_eq : ∀ k (hk : k < s + 10), v k =
      if g₁Res % (stageEntry s).Q = g₂Res % (stageEntry s).Q then
        sub₁[2 * k + 1]'(hlen₁ ▸ by omega) else sub₂[k]'(hlen₂ ▸ by omega) := fun k hk ↦ by
    dsimp only [v]; split_ifs <;> rfl
  have huv_prop : ∀ k < s + 10,
      u k ∈ (stageEntry s).preB ∧ v k ∈ (stageEntry s).preB ∧ u k ≠ v k ∧
      100 * u k ≤ (stageEntry s).U ∧ 100 * v k ≤ (stageEntry s).U ∧
      u k % (stageEntry s).Q = g₁Res % (stageEntry s).Q ∧
      v k % (stageEntry s).Q = g₂Res % (stageEntry s).Q := by
    intro k hk
    rw [hu_eq k hk, hv_eq k hk]
    split_ifs with hres
    · have hu_mem : sub₁[2 * k]'(hlen₁ ▸ by omega) ∈ sub₁ := List.getElem_mem _
      have hv_mem : sub₁[2 * k + 1]'(hlen₁ ▸ by omega) ∈ sub₁ := List.getElem_mem _
      have hu := hsub₁ _ hu_mem
      have hv := hsub₁ _ hv_mem
      have hlt : sub₁[2 * k]'(hlen₁ ▸ by omega) < sub₁[2 * k + 1]'(hlen₁ ▸ by omega) :=
        List.pairwise_iff_getElem.mp hpw₁ (2 * k) (2 * k + 1)
          (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) (by omega)
      exact ⟨hu.1, hv.1, ne_of_lt hlt, hu.2.2.1, hv.2.2.1, hu.2.2.2, hv.2.2.2.trans hres⟩
    · have hu_mem : sub₁[k]'(hlen₁ ▸ by omega) ∈ sub₁ := List.getElem_mem _
      have hv_mem : sub₂[k]'(hlen₂ ▸ by omega) ∈ sub₂ := List.getElem_mem _
      have hu := hsub₁ _ hu_mem
      have hv := hsub₂ _ hv_mem
      have hne : sub₁[k]'(hlen₁ ▸ by omega) ≠ sub₂[k]'(hlen₂ ▸ by omega) := fun heq ↦
        hres (by rw [← hu.2.2.2, ← hv.2.2.2, heq])
      exact ⟨hu.1, hv.1, hne, hu.2.2.1, hv.2.2.1, hu.2.2.2, hv.2.2.2⟩
  have huv_strict : ∀ k₁ k₂, k₁ < k₂ → k₂ < s + 10 →
      u k₁ < u k₂ ∧ v k₁ < v k₂ := by
    intro k₁ k₂ hk₁₂ hk₂
    have hk₁ : k₁ < s + 10 := hk₁₂.trans hk₂
    rw [hu_eq k₁ hk₁, hu_eq k₂ hk₂, hv_eq k₁ hk₁, hv_eq k₂ hk₂]
    split_ifs
    · exact ⟨List.pairwise_iff_getElem.mp hpw₁ (2 * k₁) (2 * k₂)
          (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) (by omega),
        List.pairwise_iff_getElem.mp hpw₁ (2 * k₁ + 1) (2 * k₂ + 1)
          (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) (by omega)⟩
    · exact ⟨List.pairwise_iff_getElem.mp hpw₁ k₁ k₂
          (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) hk₁₂,
        List.pairwise_iff_getElem.mp hpw₂ k₁ k₂
          (hlen₂ ▸ by omega) (hlen₂ ▸ by omega) hk₁₂⟩
  have huv_disj : ∀ k₁ k₂, k₁ < s + 10 → k₂ < s + 10 → k₁ ≠ k₂ →
      Disjoint ({u k₁, v k₁} : Finset ℕ) {u k₂, v k₂} := by
    intro k₁ k₂ hk₁ hk₂ hk₁₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rw [hu_eq k₁ hk₁, hv_eq k₁ hk₁] at hz₁
    rw [hu_eq k₂ hk₂, hv_eq k₂ hk₂] at hz₂
    split_ifs at hz₁ hz₂ with hres
    · have hp_inj : ∀ i j (hi : i < sub₁.length) (hj : j < sub₁.length),
          sub₁[i]'hi = sub₁[j]'hj → i = j := fun i j hi hj hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd hij (ne_of_lt (List.pairwise_iff_getElem.mp hpw₁ i j hi hj hlt))
        · rfl
        · exact absurd hij.symm (ne_of_lt (List.pairwise_iff_getElem.mp hpw₁ j i hj hi hgt))
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      · exact hk₁₂ (by have := hp_inj _ _ _ _ h; omega)
      · exact absurd (hp_inj _ _ _ _ h) (by omega)
      · exact absurd (hp_inj _ _ _ _ h) (by omega)
      · exact hk₁₂ (by have := hp_inj _ _ _ _ h; omega)
    · have hu₁ := (hsub₁ _ (List.getElem_mem (hlen₁ ▸ by omega : k₁ < sub₁.length))).2.2.2
      have hv₁ := (hsub₂ _ (List.getElem_mem (hlen₂ ▸ by omega : k₁ < sub₂.length))).2.2.2
      have hu₂ := (hsub₁ _ (List.getElem_mem (hlen₁ ▸ by omega : k₂ < sub₁.length))).2.2.2
      have hv₂ := (hsub₂ _ (List.getElem_mem (hlen₂ ▸ by omega : k₂ < sub₂.length))).2.2.2
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
      · rcases lt_trichotomy k₁ k₂ with hlt | h_eq | hgt
        · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hpw₁ k₁ k₂
            (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) hlt))
        · exact hk₁₂ h_eq
        · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hpw₁ k₂ k₁
            (hlen₁ ▸ by omega) (hlen₁ ▸ by omega) hgt))
      · rw [h] at hu₁; exact hres (hu₁.symm.trans hv₂)
      · rw [h] at hv₁; exact hres (hu₂.symm.trans hv₁)
      · rcases lt_trichotomy k₁ k₂ with hlt | h_eq | hgt
        · exact absurd h (ne_of_lt (List.pairwise_iff_getElem.mp hpw₂ k₁ k₂
            (hlen₂ ▸ by omega) (hlen₂ ▸ by omega) hlt))
        · exact hk₁₂ h_eq
        · exact absurd h.symm (ne_of_lt (List.pairwise_iff_getElem.mp hpw₂ k₂ k₁
            (hlen₂ ▸ by omega) (hlen₂ ▸ by omega) hgt))
  let c : ℕ → ℕ := fun k ↦ n - u k - v k
  have hc_bnd : ∀ k < s + 10, u k + v k + c k = n ∧ 100 * c k ≥ 98 * n := fun k hk ↦ by
    have hu := (huv_prop k hk).2.2.2.1
    have hv := (huv_prop k hk).2.2.2.2.1
    dsimp only [c]
    omega
  have hc_strict_dec : ∀ k₁ k₂, k₁ < k₂ → k₂ < s + 10 → c k₂ < c k₁ := by
    intro k₁ k₂ hk₁₂ hk₂
    have hk₁ : k₁ < s + 10 := hk₁₂.trans hk₂
    have hst := huv_strict k₁ k₂ hk₁₂ hk₂
    have hb₁ := (hc_bnd k₁ hk₁).1
    have hb₂ := (hc_bnd k₂ hk₂).1
    omega
  have hc_mod_props : ∀ k < s + 10,
      isBaseRC (c k) ∧ c k % 48001 ≤ 5000 ∧
      (∀ r : ℕ, (stageEntry r).T ≤ c k → c k < (stageEntry r).U → c k % 48001 ≤ 4982) ∧
      (∀ r : ℕ, (stageEntry r).U ≤ c k → isStageRC_R (stageEntry r).S (c k)) ∧
      (stageEntry 0).T ≤ c k := by
    intro k hk
    have hp := huv_prop k hk
    have hsum_eq : u k + v k + c k = n := (hc_bnd k hk).1
    have hQ := stageModQ_dvd s
    have hu39 : u k % 39 = r₁ % 39 := by
      have h1 := crt_mod_of_dvd hQ.1 hp.2.2.2.2.2.1
      exact h1.trans hg₁_spec.2.1
    have hv39 : v k % 39 = r₂ % 39 := by
      have h1 := crt_mod_of_dvd hQ.1 hp.2.2.2.2.2.2
      exact h1.trans hg₂_spec.2.1
    have hc39 : c k % 39 = c₀ := mod_eq_of_add2_mod_eq (by decide) hc₀39 hu39 hv39
      (by rw [hsum_eq, ← hsum39])
    have hc_base39 : isBaseRC (c k) := by
      rw [isBaseRC_iff, hc39]
      rwa [isBaseRC_iff, Nat.mod_eq_of_lt hc₀39] at hc₀
    have hu48 : u k % 48001 = f₁ % 48001 := by
      have h1 := crt_mod_of_dvd hQ.2.1 hp.2.2.2.2.2.1
      exact h1.trans hg₁_spec.2.2.1
    have hv48 : v k % 48001 = f₂ % 48001 := by
      have h1 := crt_mod_of_dvd hQ.2.1 hp.2.2.2.2.2.2
      exact h1.trans hg₂_spec.2.2.1
    have hc48 : c k % 48001 = c₄₈ := mod_eq_of_add2_mod_eq (by decide) hc₄₈_lt hu48 hv48
      (by rw [hsum_eq, ← hsum48])
    have hc48_le : c k % 48001 ≤ 4982 := by
      rw [hc48]
      rwa [isFixRCTrans_iff, Nat.mod_eq_of_lt hc₄₈_lt] at hc₄₈
    have hc_stageR : ∀ j : ℕ, (stageEntry j).U ≤ c k → isStageRC_R (stageEntry j).S (c k) := by
      intro j hjU
      have hj_le : j ≤ s := by
        by_contra hgt
        push Not at hgt
        have h1 : (stageEntry (s + 1)).U ≤ (stageEntry j).U :=
          stageEntry_U_strictMono.monotone hgt
        omega
      have hpj := haR_prop j
      have hRj_pos := (stageEntry_spec j).R_pos
      have hRj_dvd := hQ.2.2 j hj_le
      have huR : u k % (stageEntry j).R = aR j % (stageEntry j).R := by
        have h1 := crt_mod_of_dvd hRj_dvd hp.2.2.2.2.2.1
        have h2 := hg₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
        rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
        exact h1.trans h2
      have hvR : v k % (stageEntry j).R = bR j % (stageEntry j).R := by
        have h1 := crt_mod_of_dvd hRj_dvd hp.2.2.2.2.2.2
        have h2 := hg₂_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
        rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
        exact h1.trans h2
      have hcR : c k % (stageEntry j).R = cR j :=
        mod_eq_of_add2_mod_eq hRj_pos hpj.2.2.1 huR hvR (by rw [hsum_eq, ← hpj.2.2.2.2.2.2])
      rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, hcR]
      rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, Nat.mod_eq_of_lt hpj.2.2.1] at hpj
      exact hpj.2.2.2.2.2.1
    have hT0_c : (stageEntry 0).T ≤ c k := by
      have hT0 := T0_mul_400_lt_U s
      have h100c := (hc_bnd k hk).2
      omega
    exact ⟨hc_base39, le_trans hc48_le (by omega), fun _ _ _ ↦ hc48_le, hc_stageR, hT0_c⟩
  let I := (Finset.range (s + 10)).filter (fun k ↦ c k ∉ B_CE)
  have hbad_sub : ((Finset.range (s + 10)) \ I).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hk₁ hk₂
    have hk₁_B : c k₁ ∈ B_CE := by
      by_contra hnot
      exact hk₁.2 ⟨Finset.mem_range.mpr hk₁.1, hnot⟩
    have hk₂_B : c k₂ ∈ B_CE := by
      by_contra hnot
      exact hk₂.2 ⟨Finset.mem_range.mpr hk₂.1, hnot⟩
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hclt := hc_strict_dec k₁ k₂ hlt hk₂.1
      have h4 := B_CE_4lt hk₂_B hk₁_B hclt
      have h98 := (hc_bnd k₂ hk₂.1).2
      have hle := (hc_bnd k₁ hk₁.1).1
      have hn_pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2 ^ 20) (sp.U_two20.trans hlo)
      omega
    · rfl
    · exfalso
      have hclt := hc_strict_dec k₂ k₁ hgt hk₁.1
      have h4 := B_CE_4lt hk₁_B hk₂_B hclt
      have h98 := (hc_bnd k₁ hk₁.1).2
      have hle := (hc_bnd k₂ hk₂.1).1
      have hn_pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2 ^ 20) (sp.U_two20.trans hlo)
      omega
  have hI_card : s + 9 ≤ I.card := by
    have hsub : I ⊆ Finset.range (s + 10) := Finset.filter_subset _ _
    have h1 : (Finset.range (s + 10) \ I).card =
        (Finset.range (s + 10)).card - I.card := Finset.card_sdiff_of_subset hsub
    rw [Finset.card_range] at h1
    omega
  let mkRep : ℕ → Finset ℕ × ℕ := fun k ↦ ({u k, v k}, c k)
  let ℱ := I.image mkRep
  have hmkRep_inj : Set.InjOn mkRep (I : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have hc_eq : c k₁ = c k₂ := congrArg Prod.snd heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd hc_eq (ne_of_gt (hc_strict_dec k₁ k₂ hlt hk₂.1))
    · rfl
    · exact absurd hc_eq (ne_of_lt (hc_strict_dec k₂ k₁ hgt hk₁.1))
  have hℱ : IsDisjointRepFamily 3 B_CE C_CE n ℱ := by
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · rw [Finset.mem_image] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      have hk_rng : k < s + 10 := (Finset.mem_filter.mp hk).1 |> Finset.mem_range.mp
      have hk_notB : c k ∉ B_CE := (Finset.mem_filter.mp hk).2
      have hp := huv_prop k hk_rng
      have hcm := hc_mod_props k hk_rng
      refine ⟨?_, Finset.card_pair hp.2.2.1, ?_, ?_⟩
      · intro z hz
        dsimp only [mkRep] at hz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact stageEntry_preB_mem_B_CE hp.1
        · exact stageEntry_preB_mem_B_CE hp.2.1
      · rw [mem_C_CE_iff]
        exact ⟨hk_notB, hcm.2.2.2.2, Or.inr ⟨hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2.1⟩⟩
      · simp only [mkRep, Finset.sum_pair hp.2.2.1]
        have := (hc_bnd k hk_rng).1
        omega
    · intro p₁ hp₁ p₂ hp₂ hp₁₂
      rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      obtain ⟨k₁, hk₁, rfl⟩ := hp₁
      obtain ⟨k₂, hk₂, rfl⟩ := hp₂
      have hk₁_rng : k₁ < s + 10 := (Finset.mem_filter.mp hk₁).1 |> Finset.mem_range.mp
      have hk₂_rng : k₂ < s + 10 := (Finset.mem_filter.mp hk₂).1 |> Finset.mem_range.mp
      have hk₁₂ : k₁ ≠ k₂ := fun heq ↦ hp₁₂ (by subst heq; rfl)
      have hdisj_uv := huv_disj k₁ k₂ hk₁_rng hk₂_rng hk₁₂
      have hc_ne : c k₁ ≠ c k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · exact ne_of_gt (hc_strict_dec k₁ k₂ hlt hk₂_rng)
        · exact absurd heq hk₁₂
        · exact ne_of_lt (hc_strict_dec k₂ k₁ hgt hk₁_rng)
      have hn_pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2 ^ 20) (sp.U_two20.trans hlo)
      have hu₁_lt_c₂ : u k₁ < c k₂ := by
        have := (huv_prop k₁ hk₁_rng).2.2.2.1
        have := (hc_bnd k₂ hk₂_rng).2
        omega
      have hv₁_lt_c₂ : v k₁ < c k₂ := by
        have := (huv_prop k₁ hk₁_rng).2.2.2.2.1
        have := (hc_bnd k₂ hk₂_rng).2
        omega
      have hu₂_lt_c₁ : u k₂ < c k₁ := by
        have := (huv_prop k₂ hk₂_rng).2.2.2.1
        have := (hc_bnd k₁ hk₁_rng).2
        omega
      have hv₂_lt_c₁ : v k₂ < c k₁ := by
        have := (huv_prop k₂ hk₂_rng).2.2.2.2.1
        have := (hc_bnd k₁ hk₁_rng).2
        omega
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [mkRep, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
      rcases hz₁ with rfl | rfl | rfl <;> rcases hz₂ with h | h | h
      · exact hc_ne h
      · omega
      · omega
      · omega
      · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_insert_self _ _)
          (h ▸ Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hdisj_uv (Finset.mem_insert_self _ _)
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · omega
      · exact Finset.disjoint_left.mp hdisj_uv
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (h ▸ Finset.mem_insert_self _ _)
      · exact Finset.disjoint_left.mp hdisj_uv
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcard : ℱ.card = I.card := Finset.card_image_of_injOn hmkRep_inj
  exact hI_card.trans (hcard ▸ hℱ.card_le_disjointRepCount)

/-- Unbounded disjoint representation count `disjointRepCount 3 B_CE C_CE n → ∞`. -/
theorem B_CE_C_CE_r_tendsto :
    Filter.Tendsto (disjointRepCount 3 B_CE C_CE) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(stageEntry M).U, fun n hn ↦ ?_⟩
  have hU0 : (stageEntry 0).U ≤ n :=
    (stageEntry_U_strictMono.monotone (Nat.zero_le M)).trans hn
  obtain ⟨s, hlo, hhi⟩ := exists_stage_U_interval hU0
  have hMs : M ≤ s := by
    by_contra hlt
    push Not at hlt
    have hltU : n < (stageEntry M).U :=
      lt_of_lt_of_le hhi (stageEntry_U_strictMono.monotone hlt)
    omega
  exact le_trans (by omega : M ≤ s + 9) (disjointRepCount_ge_of_U_interval hlo hhi)

/-- `B_CE ∪ C_CE` is an asymptotic basis of order `3`. -/
theorem B_CE_C_CE_basis : (B_CE ∪ C_CE).IsAsymptoticBasisOfOrder 3 := by
  rw [Set.isAsymptoticBasisOfOrder_iff]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (B_CE_C_CE_r_tendsto.eventually (Filter.eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨ℱ, hℱ, hℱcard⟩ := exists_isDisjointRepFamily_card_eq 3 B_CE C_CE n
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by have := hN n hn; omega)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpB, hpcard, hpC, hpsum⟩ := hℱ.1 p hp
  let e := p.1.orderEmbOfFin hpcard
  have he_sum : ∑ i : Fin 2, e i = ∑ x ∈ p.1, x := by
    refine Finset.sum_bij (fun (i : Fin 2) _ ↦ e i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem p.1 hpcard i)
      (fun _ _ _ _ hij ↦ e.injective hij)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    have hmem : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hmem
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have he_sum' : (p.1.orderEmbOfFin hpcard 0) + (p.1.orderEmbOfFin hpcard 1) + p.2 = n := by
    dsimp only [e] at he_sum
    rw [Fin.sum_univ_two] at he_sum
    omega
  exact mem_nsmul_three_of_sum (Or.inl (hpB (Finset.orderEmbOfFin_mem p.1 hpcard 0)))
    (Or.inl (hpB (Finset.orderEmbOfFin_mem p.1 hpcard 1))) (Or.inr hpC) he_sum'

end DisjointRepsAndBasis

/-! ### 3. Verification of Conditions `(3)` and `(4)` and `ErdosNathansonHypotheses` -/

section Cond3AndCond4

/-- Verification of Condition `(3)` of literal Lemma 1 for `(B_CE, C_CE, 1 / 10)`. -/
theorem B_CE_C_CE_cond3 : ∀ c ∈ C_CE, ∀ W₀ : ℕ, ∃ bTuple : Fin 2 → ℕ,
    (∀ i, bTuple i ∈ B_CE) ∧
    let w := (∑ i, bTuple i) + c
    W₀ ≤ w ∧ w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE \ 3 • B_CE ∧
      ∀ c' ∈ omegaSet 3 B_CE C_CE w \ {c}, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ) := by
  intro c hc W₀
  let r := max W₀ (c + 1)
  have sp := stageEntry_spec r
  have hr_T : r ≤ (stageEntry r).T := stageEntry_T_ge_self r
  have hW₀ : W₀ ≤ (stageEntry r).T := le_trans (le_max_left _ _) hr_T
  have hc_lt_T : c < (stageEntry r).T := lt_of_lt_of_le (by omega) hr_T
  obtain ⟨g, hg_mid, _, h29, _, _⟩ := sp.midB_cond3 c (C_CE_isBaseCRes hc)
  have hg_B : g ∈ B_CE := stageEntry_midB_mem_B_CE hg_mid
  have hg_gt_T : 4 * (stageEntry r).T < g := by
    have := (sp.midB_props g hg_mid).1
    have := sp.bStar_ge
    have := sp.cStar_ge
    have := sp.T_le_U
    omega
  refine ⟨fun _ ↦ g, fun _ ↦ hg_B, ?_⟩
  dsimp only
  rw [Fin.sum_univ_two]
  set w := g + g + c
  have hw_eq : w = 2 * g + c := by omega
  have hw_ge_W₀ : W₀ ≤ w := by omega
  have hw_memA : w ∈ 3 • (B_CE ∪ C_CE) :=
    mem_nsmul_three_of_sum (Or.inl hg_B) (Or.inl hg_B) (Or.inr hc) rfl
  have hw_W : w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE :=
    uniqueCSummandSet_of_mod39_29 hw_memA (by simpa [two_mul, w] using h29)
  have hw_not_3B : w ∉ 3 • B_CE := by
    intro hmem
    obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
    rw [Fin.sum_univ_three] at hasum
    have hsort : ∀ x y z : ℕ, x ∈ B_CE → y ∈ B_CE → z ∈ B_CE →
        x ≤ y → y ≤ z → x + y + z ≠ w := by
      intro x y z hxB hyB hzB hxy hyz heq
      rcases lt_trichotomy z g with hzg | hzg_eq | hgz
      · have hz4 := B_CE_4lt hzB hg_B hzg
        omega
      · rcases lt_trichotomy y g with hyg | hyg_eq | hgy
        · have hy4 := B_CE_4lt hyB hg_B hyg
          omega
        · have hxc : x = c := by omega
          exact Set.disjoint_left.mp B_CE_C_CE_disjoint (hxc ▸ hxB) hc
        · omega
      · have hg4 := B_CE_4lt hg_B hzB hgz
        omega
    rcases le_total (a 0) (a 1) with h01 | h10 <;>
      rcases le_total (a 1) (a 2) with h12 | h21 <;>
      rcases le_total (a 0) (a 2) with h02 | h20
    · exact hsort (a 0) (a 1) (a 2) (haB 0) (haB 1) (haB 2) h01 h12 hasum
    · exact hsort (a 0) (a 1) (a 2) (haB 0) (haB 1) (haB 2) h01 h12 hasum
    · exact hsort (a 0) (a 2) (a 1) (haB 0) (haB 2) (haB 1) h02 h21 (by omega)
    · exact hsort (a 2) (a 0) (a 1) (haB 2) (haB 0) (haB 1) h20 h01 (by omega)
    · exact hsort (a 1) (a 0) (a 2) (haB 1) (haB 0) (haB 2) h10 h02 (by omega)
    · exact hsort (a 1) (a 2) (a 0) (haB 1) (haB 2) (haB 0) h12 h20 (by omega)
    · exact hsort (a 2) (a 1) (a 0) (haB 2) (haB 1) (haB 0) h21 h10 (by omega)
    · exact hsort (a 2) (a 1) (a 0) (haB 2) (haB 1) (haB 0) h21 h10 (by omega)
  refine ⟨hw_ge_W₀, ⟨hw_W, hw_not_3B⟩, fun c' ⟨hc'Ω, hc'ne⟩ ↦ ?_⟩
  rw [mem_omegaSet_iff] at hc'Ω
  obtain ⟨_, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  rw [Fin.sum_univ_two] at ha'sum
  have hc'sum : a' 0 + a' 1 + c' = w := by omega
  have hbound : ∀ x y : ℕ, x ∈ B_CE → y ∈ B_CE → x ≤ y →
      x + y + c' = w → w < 10 * c' := by
    intro x y hxB hyB hxy heq
    rcases lt_trichotomy y g with hyg | hyg_eq | hgy
    · have hy4 := B_CE_4lt hyB hg_B hyg
      omega
    · rcases lt_trichotomy x g with hxg | hxg_eq | hgx
      · have hx4 := B_CE_4lt hxB hg_B hxg
        omega
      · exact absurd (by omega : c' = c) (Set.mem_singleton_iff.not.mp hc'ne)
      · omega
    · have hg4 := B_CE_4lt hg_B hyB hgy
      omega
  have hnat : w < 10 * c' := by
    rcases le_total (a' 0) (a' 1) with h01 | h10
    · exact hbound (a' 0) (a' 1) (ha'B 0) (ha'B 1) h01 hc'sum
    · exact hbound (a' 1) (a' 0) (ha'B 1) (ha'B 0) h10 (by omega)
  have hreal : (w : ℝ) < 10 * (c' : ℝ) := by exact_mod_cast hnat
  linarith

private lemma cond4_of_isBaseRG_or_15 {b₁ : ℕ} (hb₁B : b₁ ∈ B_CE)
    (hb₁ : isBaseRG b₁ ∨ b₁ % 39 = 15) (W₀ : ℕ) :
    ∃ w : ℕ, W₀ ≤ w ∧
      ∃ bTail : Fin 2 → ℕ, (∀ i, bTail i ∈ B_CE) ∧ w = b₁ + (∑ i, bTail i) ∧
        w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE ∧
        ∀ c' ∈ omegaSet 3 B_CE C_CE w, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ) := by
  let r := max W₀ (b₁ + 1)
  have sp := stageEntry_spec r
  have hr_T : r ≤ (stageEntry r).T := stageEntry_T_ge_self r
  have hW₀ : W₀ ≤ (stageEntry r).T := le_trans (le_max_left _ _) hr_T
  have hb₁_lt_T : b₁ < (stageEntry r).T := lt_of_lt_of_le (by omega) hr_T
  obtain ⟨g₁, hg₁_mid, g₂, hg₂_mid, h4lt, hg₂_bd, _, _, h29, _, _, _⟩ :=
    sp.midB_cond4 b₁ hb₁
  have hg₁_B : g₁ ∈ B_CE := stageEntry_midB_mem_B_CE hg₁_mid
  have hg₂_B : g₂ ∈ B_CE := stageEntry_midB_mem_B_CE hg₂_mid
  have hg₁_gt_T : 4 * (stageEntry r).T < g₁ := by
    have := (sp.midB_props g₁ hg₁_mid).1
    have := sp.bStar_ge
    have := sp.cStar_ge
    have := sp.T_le_U
    omega
  have hQ_lt_g₁ : (stageEntry r).Q < g₁ := stage_Q_lt_midB hg₁_mid
  let bTail : Fin 2 → ℕ := ![g₁, g₂]
  set w := b₁ + (∑ i, bTail i)
  have hw_eq : w = b₁ + g₁ + g₂ := by
    dsimp only [w, bTail]
    rw [Fin.sum_univ_two, ← add_assoc]
    simp
  have hw_ge_W₀ : W₀ ≤ w := by omega
  have hw_memA : w ∈ 3 • (B_CE ∪ C_CE) :=
    mem_nsmul_three_of_sum (Or.inl hb₁B) (Or.inl hg₁_B) (Or.inl hg₂_B) hw_eq.symm
  have hw_W : w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE :=
    uniqueCSummandSet_of_mod39_29 hw_memA (hw_eq ▸ h29)
  refine ⟨w, hw_ge_W₀, bTail, fun i ↦ by fin_cases i <;> simp [bTail, hg₁_B, hg₂_B],
    rfl, hw_W, fun c' hc'Ω ↦ ?_⟩
  rw [mem_omegaSet_iff] at hc'Ω
  obtain ⟨hc'C, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  rw [Fin.sum_univ_two] at ha'sum
  have hc'sum : a' 0 + a' 1 + c' = w := by omega
  have hbound : ∀ x y : ℕ, x ∈ B_CE → y ∈ B_CE → x ≤ y →
      x + y + c' = w → w < 10 * c' := by
    intro x y hxB hyB hxy heq
    rcases lt_trichotomy y g₂ with hyg₂ | hyg₂_eq | hg₂y
    · have hy4 := B_CE_4lt hyB hg₂_B hyg₂
      omega
    · rcases lt_trichotomy x g₁ with hxg₁ | hxg₁_eq | hg₁x
      · have hx4 := B_CE_4lt hxB hg₁_B hxg₁
        omega
      · exfalso
        have hcb : c' = b₁ := by omega
        exact Set.disjoint_left.mp B_CE_C_CE_disjoint (hcb ▸ hb₁B) hc'C
      · have hg4 := B_CE_4lt hg₁_B hxB hg₁x
        omega
    · have hg4 := B_CE_4lt hg₂_B hyB hg₂y
      omega
  have hnat : w < 10 * c' := by
    rcases le_total (a' 0) (a' 1) with h01 | h10
    · exact hbound (a' 0) (a' 1) (ha'B 0) (ha'B 1) h01 hc'sum
    · exact hbound (a' 1) (a' 0) (ha'B 1) (ha'B 0) h10 (by omega)
  have hreal : (w : ℝ) < 10 * (c' : ℝ) := by exact_mod_cast hnat
  linarith

private lemma cond4_85 (W₀ : ℕ) :
    ∃ w : ℕ, W₀ ≤ w ∧
      ∃ bTail : Fin 2 → ℕ, (∀ i, bTail i ∈ B_CE) ∧ w = 85 + (∑ i, bTail i) ∧
        w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE ∧
        ∀ c' ∈ omegaSet 3 B_CE C_CE w, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ) := by
  let r := W₀
  have sp := stageEntry_spec r
  have hr_T : r ≤ (stageEntry r).T := stageEntry_T_ge_self r
  have hg2_B : (stageEntry r).g2 ∈ B_CE := stageEntry_g2_mem_B_CE r
  let bTail : Fin 2 → ℕ := ![85, (stageEntry r).g2]
  set w := 85 + (∑ i, bTail i)
  have hw_eq : w = 85 + 85 + (stageEntry r).g2 := by
    dsimp only [w, bTail]
    rw [Fin.sum_univ_two, ← add_assoc]
    simp
  have hw_ge_W₀ : W₀ ≤ w := by
    have := sp.g2_ge_U
    have := sp.T_le_U
    omega
  have hw_mod39 : w % 39 = 29 := by
    rw [hw_eq, Nat.add_mod, show (85 + 85) % 39 = 14 by decide, sp.g2_mod39]
  have hw_memA : w ∈ 3 • (B_CE ∪ C_CE) :=
    mem_nsmul_three_of_sum (Or.inl mem_B_CE_eightyfive) (Or.inl mem_B_CE_eightyfive)
      (Or.inl hg2_B) hw_eq.symm
  have hw_W : w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE :=
    uniqueCSummandSet_of_mod39_29 hw_memA hw_mod39
  refine ⟨w, hw_ge_W₀, bTail, fun i ↦ by fin_cases i <;> simp [bTail, mem_B_CE_eightyfive, hg2_B],
    rfl, hw_W, fun c' hc'Ω ↦ ?_⟩
  rw [mem_omegaSet_iff] at hc'Ω
  obtain ⟨hc'C, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  rw [Fin.sum_univ_two] at ha'sum
  have hc'sum : a' 0 + a' 1 + c' = w := by omega
  have hc'_ge_1000 : 1000 ≤ c' :=
    (stageEntry_spec 0).T_1000.trans (C_CE_ge_T0 hc'C)
  have hbound : ∀ x y : ℕ, x ∈ B_CE → y ∈ B_CE → x ≤ y →
      x + y + c' = w → w < 10 * c' := by
    intro x y hxB hyB hxy heq
    have hy_le : y ≤ (stageEntry r).g2 := by
      rcases B_CE_cStar_gap r hyB with hle | hge
      · exact hle
      · exfalso
        have := sp.bStar_ge
        have := sp.cStar_eq
        have := sp.g2_ge_U
        have := sp.U_two20
        omega
    rcases lt_or_eq_of_le hy_le with hlt | rfl
    · have hy4 := B_CE_4lt hyB hg2_B hlt
      have hx4 : 4 * x ≤ (stageEntry r).g2 := by omega
      have := sp.g2_ge_U
      have := sp.U_two20
      omega
    · omega
  have hnat : w < 10 * c' := by
    rcases le_total (a' 0) (a' 1) with h01 | h10
    · exact hbound (a' 0) (a' 1) (ha'B 0) (ha'B 1) h01 hc'sum
    · exact hbound (a' 1) (a' 0) (ha'B 1) (ha'B 0) h10 (by omega)
  have hreal : (w : ℝ) < 10 * (c' : ℝ) := by exact_mod_cast hnat
  linarith

private lemma cond4_bStar_bound {k g x y c' : ℕ}
    (hg_B : g ∈ B_CE) (hb_lt_g : 400 * (stageEntry k).bStar < g)
    (hc_lt_b : 5 * (stageEntry k).cStar ≤ (stageEntry k).bStar)
    (hxB : x ∈ B_CE) (hyB : y ∈ B_CE) (hxy : x ≤ y)
    (heq : x + y + c' = (stageEntry k).bStar + g + (stageEntry k).cStar)
    (hc'C : c' ∈ C_CE) (hc'ne : c' ≠ (stageEntry k).cStar) :
    (stageEntry k).bStar + g + (stageEntry k).cStar < 10 * c' := by
  have spk := stageEntry_spec k
  rcases lt_trichotomy y g with hyg | hyg_eq | hgy
  · have hy4 := B_CE_4lt hyB hg_B hyg
    omega
  · exfalso
    have hsub : x + c' = (stageEntry k).bStar + (stageEntry k).cStar := by omega
    have hc'notRC : ¬ isFixRC c' := by
      intro hrc
      have h48eq : (x + c') % 48001 = (32151 + 39851) % 48001 := by
        rw [hsub, Nat.add_mod, spk.bStar_mod48, spk.cStar_mod48]
      exact fix_rb_rc_sub_not_RC (B_CE_isFixBRes hxB) hrc h48eq
    have hc'39851 : c' % 48001 = 39851 := by
      have hfix := C_CE_isFixCRes hc'C
      rw [isFixCRes_iff] at hfix
      exact hfix.resolve_left hc'notRC
    obtain ⟨j, hj_eq⟩ := C_CE_mod48_39851_eq_cStar hc'C hc'39851
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hc'RC : isStageRC_R (stageEntry k).S (stageEntry j).cStar := by
        have hj_b := (stageEntry_spec j).bStar_ge
        have hj_last : (stageEntry j).bStar ≤ (stageState (j + 1)).lastB :=
          ((stageStateInv (j + 1)).cStar_bounds j (Nat.lt_succ_self j)).2.2.2.2.1
        have hj_T : 100 * (stageState (j + 1)).lastB ≤ (stageEntry (j + 1)).T :=
          (stageEntry_spec (j + 1)).T_lastB
        have hj_Tk : (stageEntry (j + 1)).T ≤ (stageEntry k).T :=
          stageEntry_T_strictMono.monotone hjk
        have hST := spk.S_100T
        have hS := spk.S_100
        rw [isStageRC_R_iff, Nat.mod_eq_of_lt (by omega)]
        omega
      have hxR : x % (48 * (stageEntry k).S + 1) < (stageEntry k).S / 10 ∨
          isStageB_R (stageEntry k).S x := spk.R_eq ▸ B_CE_modR_cases k hxB
      have hRk_eq : (x + (stageEntry j).cStar) % (48 * (stageEntry k).S + 1) =
          ((32 * (stageEntry k).S + 1) + (40 * (stageEntry k).S + 1)) %
            (48 * (stageEntry k).S + 1) := by
        rw [← spk.R_eq, ← hj_eq, hsub, Nat.add_mod, spk.bStar_modR, spk.cStar_modR]
      exact stageR_rb_rc_sub_not_RC spk.S_100 hxR hc'RC hRk_eq
    · exact hc'ne hj_eq
    · have hk_last : (stageEntry k).bStar ≤ (stageState (k + 1)).lastB :=
        ((stageStateInv (k + 1)).cStar_bounds k (Nat.lt_succ_self k)).2.2.2.2.1
      have hk_T : 100 * (stageState (k + 1)).lastB ≤ (stageEntry (k + 1)).T :=
        (stageEntry_spec (k + 1)).T_lastB
      have hkj_T : (stageEntry (k + 1)).T ≤ (stageEntry j).T :=
        stageEntry_T_strictMono.monotone hkj
      have hj_U := (stageEntry_spec j).T_le_U
      have hj_c := (stageEntry_spec j).cStar_ge
      have hj_u2 := (stageEntry_spec j).U_two20
      omega
  · have hg4 := B_CE_4lt hg_B hyB hgy
    omega

private lemma cond4_bStar (k W₀ : ℕ) :
    ∃ w : ℕ, W₀ ≤ w ∧
      ∃ (bTail : Fin 1 → ℕ) (c : ℕ),
        (∀ i, bTail i ∈ B_CE) ∧ c ∈ C_CE ∧ w = (stageEntry k).bStar + (∑ i, bTail i) + c ∧
        w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE \ 3 • B_CE ∧
        ∀ c' ∈ omegaSet 3 B_CE C_CE w \ {c}, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ) := by
  let r := max (k + 1) W₀
  have hkr : k < r := by omega
  have spk := stageEntry_spec k
  have spr := stageEntry_spec r
  have hr_T : r ≤ (stageEntry r).T := stageEntry_T_ge_self r
  have hW₀ : W₀ ≤ (stageEntry r).T := le_trans (le_max_right _ _) hr_T
  obtain ⟨g, hg_mid, _, hg48, hgRk, _⟩ := spr.midB_gw k (le_of_lt hkr)
  have hg_B : g ∈ B_CE := stageEntry_midB_mem_B_CE hg_mid
  have hb_B : (stageEntry k).bStar ∈ B_CE := stageEntry_bStar_mem_B_CE k
  have hc_C : (stageEntry k).cStar ∈ C_CE := cStar_mem_C_CE k
  have hb_lt_T : 100 * (stageEntry k).bStar ≤ (stageEntry r).T := by
    have h1 : (stageEntry k).bStar ≤ (stageState (k + 1)).lastB :=
      ((stageStateInv (k + 1)).cStar_bounds k (Nat.lt_succ_self k)).2.2.2.2.1
    have h2 : 100 * (stageState (k + 1)).lastB ≤ (stageEntry (k + 1)).T :=
      (stageEntry_spec (k + 1)).T_lastB
    have h3 : (stageEntry (k + 1)).T ≤ (stageEntry r).T :=
      stageEntry_T_strictMono.monotone (by omega)
    omega
  have hc_lt_b : 5 * (stageEntry k).cStar ≤ (stageEntry k).bStar := spk.bStar_ge
  have hg_gt_T : 4 * (stageEntry r).T < g := by
    have := (spr.midB_props g hg_mid).1
    have := spr.bStar_ge
    have := spr.cStar_ge
    have := spr.T_le_U
    omega
  have hb_lt_g : 400 * (stageEntry k).bStar < g := by omega
  let bTail : Fin 1 → ℕ := ![g]
  set w := (stageEntry k).bStar + (∑ i, bTail i) + (stageEntry k).cStar
  have hw_eq : w = (stageEntry k).bStar + g + (stageEntry k).cStar := by
    dsimp only [w, bTail]
    rw [Fin.sum_univ_one]
    simp
  have hw_ge_W₀ : W₀ ≤ w := by omega
  have hw_mod48 : w % 48001 = 16000 := by
    rw [hw_eq, Nat.add_mod ((stageEntry k).bStar + g) (stageEntry k).cStar 48001,
      Nat.add_mod (stageEntry k).bStar g 48001, spk.bStar_mod48, hg48, spk.cStar_mod48]
  have hw_modRk : w % (stageEntry k).R = 16 * (stageEntry k).S := by
    rw [hw_eq]
    have hS := spk.S_100
    have hR := spk.R_eq
    have h1 : ((stageEntry k).bStar + g + (stageEntry k).cStar) % (stageEntry k).R =
        ((32 * (stageEntry k).S + 1) + 40 * (stageEntry k).S +
          (40 * (stageEntry k).S + 1)) % (stageEntry k).R := by
      rw [Nat.add_mod ((stageEntry k).bStar + g) (stageEntry k).cStar,
        Nat.add_mod (stageEntry k).bStar g, spk.bStar_modR, hgRk, spk.cStar_modR, Nat.mod_add_mod]
    rw [h1, show 32 * (stageEntry k).S + 1 + 40 * (stageEntry k).S +
        (40 * (stageEntry k).S + 1) =
        (48 * (stageEntry k).S + 1) * 2 + 16 * (stageEntry k).S by omega,
      ← hR, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hw_not_3B : w ∉ 3 • B_CE := by
    intro hmem
    obtain ⟨a, haB, hasum⟩ := Set.mem_nsmul_iff_fin.mp hmem
    rw [Fin.sum_univ_three] at hasum
    have hne := fix_three_B_ne_16000 (B_CE_isFixBRes (haB 0)) (B_CE_isFixBRes (haB 1))
      (B_CE_isFixBRes (haB 2))
    exact hne (by simpa [hasum] using hw_mod48)
  have hw_memA : w ∈ 3 • (B_CE ∪ C_CE) :=
    mem_nsmul_three_of_sum (Or.inl hb_B) (Or.inl hg_B) (Or.inr hc_C) hw_eq.symm
  have hno2C : ∀ x u v : ℕ, x ∈ B_CE ∪ C_CE → u ∈ C_CE → v ∈ C_CE →
      x + u + v ≠ w := by
    intro x u v hxA huC hvC heq
    rcases hxA with hxB | hxC
    · by_cases hxgex : x % 48001 = 6017
      · obtain ⟨t, hx_pre⟩ := B_CE_mod48_6017_eq_preB hxB hxgex
        have hx_stage : ∀ j ≤ t, isStageRG_R (stageEntry j).S x := by
          rcases ((stageEntry_spec t).preB_props x hx_pre).2.2.2 with ⟨hfix, _⟩ | ⟨_, hst⟩
          · exfalso
            rw [isFixRG_iff, hxgex] at hfix
            omega
          · exact hst
        have hnot_trans : ∀ u' v' : ℕ, u' ∈ C_CE → v' ∈ C_CE →
            x + u' + v' = w → ¬ ((stageEntry k).T ≤ u' ∧ u' < (stageEntry k).U ∧
              u' % 48001 ≤ 4982) := by
          intro u' v' hu' hv' heq' htr
          have hv'_ne : v' % 48001 ≠ 39851 := by
            intro h39851
            exact fix_gex_rc_C_ne_16000 hxgex h39851 (C_CE_isFixCRes hu')
              (by rw [show x + v' + u' = w by omega]; exact hw_mod48)
          have hv'_le : v' % 48001 ≤ 5000 := by
            have hv'_fix := C_CE_isFixCRes hv'
            rw [isFixCRes_iff, isFixRC_iff] at hv'_fix
            exact hv'_fix.resolve_right hv'_ne
          have hmod' : (x + u' + v') % 48001 = 16000 := by rw [heq']; exact hw_mod48
          rw [Nat.add_mod (x + u') v' 48001, Nat.add_mod x u' 48001, hxgex] at hmod'
          have hu48 := htr.2.2
          omega
        have huR : isStageC_R (stageEntry k).S u :=
          (C_CE_modR_cases k huC).resolve_left (hnot_trans u v huC hvC heq)
        have hvR : isStageC_R (stageEntry k).S v :=
          (C_CE_modR_cases k hvC).resolve_left (hnot_trans v u hvC huC (by omega))
        rcases lt_or_ge t k with htk | hkt
        · have h100x : 100 * x ≤ (stageEntry k).T :=
            stageBBlock_lt_T_of_lt htk (by
              rw [stageBBlock_def]
              exact List.mem_append_left _ (List.mem_append_left _ hx_pre))
          have hx_small : x % (stageEntry k).R < (stageEntry k).S / 10 := by
            have hT := spk.T_1000
            have hST := spk.S_100T
            have hR := spk.R_eq
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have huA : isStageA_R (stageEntry k).S u := by
            rw [isStageA_R_iff]; exact Or.inr huR
          have hvA : isStageA_R (stageEntry k).S v := by
            rw [isStageA_R_iff]; exact Or.inr hvR
          exact stageR_small_add_A_sq_ne_bp spk.S_100
            (spk.R_eq ▸ hx_small) huA hvA
            (by rw [← spk.R_eq, heq]; exact hw_modRk)
        · have hxRG := hx_stage k hkt
          have hxB_R : isStageB_R (stageEntry k).S x := by
            rw [isStageB_R_iff]; exact Or.inl hxRG
          have hxgex_R : x % (48 * (stageEntry k).S + 1) ≠ 6 * (stageEntry k).S + 17 := by
            have hS := spk.S_100
            rw [isStageRG_R_iff] at hxRG
            omega
          exact stageR_B_noGex_two_C_ne_bp spk.S_100 hxB_R hxgex_R huR hvR
            (by rw [← spk.R_eq, heq]; exact hw_modRk)
      · exact fix_B_noGex_two_C_ne_16000 (B_CE_isFixBRes hxB) hxgex
          (C_CE_isFixCRes huC) (C_CE_isFixCRes hvC) (by rw [heq]; exact hw_mod48)
    · exact fix_three_C_ne_16000 (C_CE_isFixCRes hxC) (C_CE_isFixCRes huC)
        (C_CE_isFixCRes hvC) (by rw [heq]; exact hw_mod48)
  have hw_W : w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE := by
    refine ⟨hw_memA, fun a ha hasum i j hij hiC hjC ↦ ?_⟩
    have hsum : a 0 + a 1 + a 2 = w := by simpa [Fin.sum_univ_three] using hasum
    fin_cases i <;> fin_cases j <;> dsimp only at hij hiC hjC
    · exact absurd rfl hij
    · exact hno2C (a 2) (a 0) (a 1) (ha 2) hiC hjC (by omega)
    · exact hno2C (a 1) (a 0) (a 2) (ha 1) hiC hjC (by omega)
    · exact hno2C (a 2) (a 1) (a 0) (ha 2) hiC hjC (by omega)
    · exact absurd rfl hij
    · exact hno2C (a 0) (a 1) (a 2) (ha 0) hiC hjC (by omega)
    · exact hno2C (a 1) (a 2) (a 0) (ha 1) hiC hjC (by omega)
    · exact hno2C (a 0) (a 2) (a 1) (ha 0) hiC hjC (by omega)
    · exact absurd rfl hij
  refine ⟨w, hw_ge_W₀, bTail, (stageEntry k).cStar, fun i ↦ by fin_cases i; exact hg_B, hc_C, rfl,
    ⟨hw_W, hw_not_3B⟩, fun c' ⟨hc'Ω, hc'ne⟩ ↦ ?_⟩
  rw [mem_omegaSet_iff] at hc'Ω
  obtain ⟨hc'C, hc'w, hc'mem⟩ := hc'Ω
  obtain ⟨a', ha'B, ha'sum⟩ := Set.mem_nsmul_iff_fin.mp hc'mem
  rw [Fin.sum_univ_two] at ha'sum
  have hc'sum : a' 0 + a' 1 + c' = (stageEntry k).bStar + g + (stageEntry k).cStar := by
    rw [ha'sum, Nat.sub_add_cancel hc'w, hw_eq]
  have hc'ne' : c' ≠ (stageEntry k).cStar := Set.mem_singleton_iff.not.mp hc'ne
  have hnat : w < 10 * c' := by
    rw [hw_eq]
    rcases le_total (a' 0) (a' 1) with h01 | h10
    · exact cond4_bStar_bound hg_B hb_lt_g hc_lt_b (ha'B 0) (ha'B 1) h01 hc'sum hc'C hc'ne'
    · exact cond4_bStar_bound hg_B hb_lt_g hc_lt_b (ha'B 1) (ha'B 0) h10
        (by rw [add_comm (a' 1) (a' 0)]; exact hc'sum) hc'C hc'ne'
  have hreal : (w : ℝ) < 10 * (c' : ℝ) := by exact_mod_cast hnat
  linarith

/-- Verification of Condition `(4)` of literal Lemma 1 for `(B_CE, C_CE, 1 / 10)`. -/
theorem B_CE_C_CE_cond4 : ∀ b₁ ∈ B_CE, ∀ W₀ : ℕ, ∃ w : ℕ, W₀ ≤ w ∧
    ((∃ (bTail : Fin 1 → ℕ) (c : ℕ),
        (∀ i, bTail i ∈ B_CE) ∧ c ∈ C_CE ∧ w = b₁ + (∑ i, bTail i) + c ∧
        w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE \ 3 • B_CE ∧
        ∀ c' ∈ omegaSet 3 B_CE C_CE w \ {c}, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ)) ∨
     (∃ (bTail : Fin 2 → ℕ),
        (∀ i, bTail i ∈ B_CE) ∧ w = b₁ + (∑ i, bTail i) ∧
        w ∈ uniqueCSummandSet 3 (B_CE ∪ C_CE) C_CE ∧
        ∀ c' ∈ omegaSet 3 B_CE C_CE w, (1 / 10 : ℝ) * (w : ℝ) < (c' : ℝ))) := by
  intro b₁ hb₁B W₀
  rcases mem_B_CE_cases.mp hb₁B with rfl | rfl | ⟨k, hk⟩
  · obtain ⟨w, hwW₀, bTail, hbT, hweq, hwW, hwΩ⟩ :=
      cond4_of_isBaseRG_or_15 hb₁B (Or.inl (by rw [isBaseRG_iff]; simp)) W₀
    exact ⟨w, hwW₀, Or.inr ⟨bTail, hbT, hweq, hwW, hwΩ⟩⟩
  · obtain ⟨w, hwW₀, bTail, hbT, hweq, hwW, hwΩ⟩ := cond4_85 W₀
    exact ⟨w, hwW₀, Or.inr ⟨bTail, hbT, hweq, hwW, hwΩ⟩⟩
  · rw [stageBBlock_def] at hk
    rcases List.mem_append.mp hk with hpg | hmid
    · rcases List.mem_append.mp hpg with hpre | hgb
      · obtain ⟨w, hwW₀, bTail, hbT, hweq, hwW, hwΩ⟩ := cond4_of_isBaseRG_or_15 hb₁B
          (Or.inl ((stageEntry_spec k).preB_props b₁ hpre).2.2.1) W₀
        exact ⟨w, hwW₀, Or.inr ⟨bTail, hbT, hweq, hwW, hwΩ⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgb
        rcases hgb with rfl | rfl
        · obtain ⟨w, hwW₀, bTail, hbT, hweq, hwW, hwΩ⟩ := cond4_of_isBaseRG_or_15 hb₁B
            (Or.inr (stageEntry_spec k).g2_mod39) W₀
          exact ⟨w, hwW₀, Or.inr ⟨bTail, hbT, hweq, hwW, hwΩ⟩⟩
        · obtain ⟨w, hwW₀, bTail, c, hbT, hcC, hweq, hwW, hwΩ⟩ := cond4_bStar k W₀
          exact ⟨w, hwW₀, Or.inl ⟨bTail, c, hbT, hcC, hweq, hwW, hwΩ⟩⟩
    · obtain ⟨w, hwW₀, bTail, hbT, hweq, hwW, hwΩ⟩ := cond4_of_isBaseRG_or_15 hb₁B
        (Or.inl ((stageEntry_spec k).midB_props b₁ hmid).2.1) W₀
      exact ⟨w, hwW₀, Or.inr ⟨bTail, hbT, hweq, hwW, hwΩ⟩⟩

/-- Complete witness that `(B_CE, C_CE, b_CE, 1 / 10)` satisfies `ErdosNathansonHypotheses`
for `h = 3`. -/
theorem erdosNathansonHypotheses_CE :
    ErdosNathansonHypotheses 3 B_CE C_CE b_CE (1 / 10 : ℝ) :=
  ⟨by decide, B_CE_C_CE_disjoint, B_CE_C_CE_basis, by norm_num, by norm_num,
    b_CE_strictMono, B_CE_def.symm, fun i ↦ by simpa using b_CE_lacunary i,
    B_CE_C_CE_r_tendsto, B_CE_C_CE_cond3, B_CE_C_CE_cond4⟩

end Cond3AndCond4

end Papers.arxiv_2609_08706

end
