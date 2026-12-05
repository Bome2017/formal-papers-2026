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

public import Papers.arxiv_2609_08706.CounterexampleCounting
public import Papers.arxiv_2609_08706.CounterexampleHypotheses
public import Papers.arxiv_2609_08706.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample Refuting Literal Lemma 1 of `arXiv:2609.08706`

Constructs the explicit refutation `exists_counterexample_erdos_nathanson` showing that the
literal statement of Lemma 1 (`\label{lem1}`, `Chenyang20260908.tex:122–169`, `arXiv:2609.08706`)
fails without the cofinality requirement in condition `(4)(a)` (`h = 3`, `δ = 1 / 10`, sets
`B_CE` and `C_CE`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`:
  witnesses `(3, B_CE, C_CE, b_CE, 1 / 10)` satisfying `ErdosNathansonHypotheses` while
  admitting no `C' ⊆ C_CE` making `B_CE ∪ C'` a minimal asymptotic basis of order `3` with
  `(C_CE \ C')(x) ≤ 2 B_CE(x)^2`.

## Source correspondence

Formalizes the source erratum refutation for Lemma 1 (`\label{lem1}`,
`Chenyang20260908.tex:122–169`, specifically condition `(4)(a)` at `line 149`,
`arXiv:2609.08706`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped Pointwise Topology

namespace Papers.arxiv_2609_08706

/-! ### 1. Arithmetic, Modular, and Representation Helpers -/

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
      rw [hq1z] at hd1; rw [hq2e] at hd2; simp only [mul_zero, zero_add, mul_one] at hd1 hd2
      omega
  · have hq1e : (x + c % m) / m = 1 := by omega
    rcases Nat.eq_zero_or_pos ((x + c') / m) with hq2z | hq2p
    · rw [hq1e] at hd1; rw [hq2z] at hd2; simp only [mul_zero, zero_add, mul_one] at hd1 hd2
      omega
    · have hq2e : (x + c') / m = 1 := by omega
      rw [hq1e] at hd1; rw [hq2e] at hd2; simp only [mul_one] at hd1 hd2; omega

private lemma mem_nsmul_three_of_sum {S : Set ℕ} {x y z w : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hsum : x + y + z = w) :
    w ∈ 3 • S := by
  refine Set.mem_nsmul_iff_fin.mpr ⟨![x, y, z], fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [hx, hy, hz]
  · rw [Fin.sum_univ_three]
    simpa [add_assoc] using (by omega : x + y + z = w)

private lemma T0_mul_400_lt_U (s : ℕ) : 400 * (stageEntry 0).T < (stageEntry s).U := by
  have hs := stageEntry_spec s
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hs.seg_nonempty.2.1
  have hpx := hs.preB_props x hx
  have hT0s : (stageEntry 0).T ≤ (stageEntry s).T :=
    stageEntry_T_strictMono.monotone (Nat.zero_le s)
  omega

private lemma B_CE_pos {x : ℕ} (hx : x ∈ B_CE) : 1 ≤ x :=
  le_trans (by decide : 1 ≤ 19) (B_CE_ge_19 hx)

private lemma C_CE_pos {c : ℕ} (hc : c ∈ C_CE) : 1 ≤ c :=
  (by decide : 1 ≤ 1000).trans ((stageEntry_spec 0).T_1000.trans (C_CE_ge_T0 hc))

private lemma B_CE_mod48_40000_eq_midB {x : ℕ} (hx : x ∈ B_CE) (hm : x % 48001 = 40000) :
    ∃ t : ℕ, x ∈ (stageEntry t).midB := by
  rcases mem_B_CE_cases.mp hx with rfl | rfl | ⟨t, ht⟩
  · contradiction
  · contradiction
  · have sp := stageEntry_spec t
    rw [stageBBlock_def] at ht
    rcases List.mem_append.mp ht with hpg | hmid
    · rcases List.mem_append.mp hpg with hpre | hgb
      · exfalso
        rcases (sp.preB_props x hpre).2.2.2 with ⟨hfix, _⟩ | ⟨h6, _⟩
        · rw [isFixRG_iff, hm] at hfix
          omega
        · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgb
        rcases hgb with rfl | rfl
        · exfalso; have := sp.g2_mod48; omega
        · exfalso; have := sp.bStar_mod48; omega
    · exact ⟨t, hmid⟩

private lemma exists_pre_add_two_C_of_non29_nonMiss {C' : Set ℕ} {n : ℕ}
    (hU0 : (stageEntry 0).U ≤ n) (h39 : n % 39 ≠ 29)
    (h48 : n % 48001 < 15964 ∨ 16000 < n % 48001)
    (hB_cnt : prefixCount B_CE (n : ℝ) ≤ Nat.log 2 n + 1)
    (hC_diff : (prefixCount (C_CE \ C') (n : ℝ) : ℝ) ≤ 2 * (prefixCount B_CE (n : ℝ) : ℝ) ^ 2) :
    ∃ g c₁ c₂ : ℕ, g ∈ B_CE ∧ isBaseRG g ∧ c₁ ∈ C' ∧ c₂ ∈ C' ∧ g + c₁ + c₂ = n := by
  classical
  obtain ⟨s, hlo, hhi⟩ := exists_stage_U_interval hU0
  have sp := stageEntry_spec s
  have ih := stageStateInv (s + 1)
  have hQprev_prod : (stageEntry s).Q =
      39 * 48001 * ((stageState (s + 1)).entries.map StageEntry.R).prod := by
    rw [← stageState_Qprev_succ s, ih.Qprev_eq, ih.Pprod_eq]
  obtain ⟨r₀, c₁_39, c₂_39, _, hc₁_39_lt, hc₂_39_lt, hr₀, hc₁_39, hc₂_39, hsum39⟩ :=
    base_exists_RG_add_two_RC h39
  obtain ⟨f₀, c₁_48, c₂_48, _, hc₁_48_lt, hc₂_48_lt, hf₀, hc₁_48, hc₂_48, hsum48⟩ :=
    fix_RG_add_two_RCTrans h48
  have hR_ex : ∀ j : ℕ, ∃ a c₁ c₂ : ℕ,
      a < (stageEntry j).R ∧ c₁ < (stageEntry j).R ∧ c₂ < (stageEntry j).R ∧
      (isStageRG_R (stageEntry j).S a ∨ a % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∧
      isStageRC_R (stageEntry j).S c₁ ∧ isStageRC_R (stageEntry j).S c₂ ∧
      (a + c₁ + c₂) % (stageEntry j).R = n % (stageEntry j).R := fun j ↦ by
    have spj := stageEntry_spec j
    have hS := spj.S_100
    have hR := spj.R_eq
    by_cases hnR : n % (stageEntry j).R = 16 * (stageEntry j).S
    · obtain ⟨c₁, hc₁, c₂, hc₂, hrc₁, hrc₂, hsum⟩ := stageR_gex_add_two_RC hS
      refine ⟨6 * (stageEntry j).S + 17, c₁, c₂, by omega, by omega, by omega,
        Or.inr (Nat.mod_eq_of_lt (by omega)), hrc₁, hrc₂, ?_⟩
      rw [hnR, hR]
      exact hsum
    · obtain ⟨a, ha, haRG, c₁, hc₁, c₂, hc₂, hrc₁, hrc₂, hsum⟩ :=
        stageR_RG_add_two_RC hS n (hR ▸ hnR)
      rw [← hR] at ha hc₁ hc₂ hsum
      exact ⟨a, c₁, c₂, ha, hc₁, hc₂, Or.inl haRG, hrc₁, hrc₂, hsum⟩
  let aR : ℕ → ℕ := fun j ↦ (hR_ex j).choose
  let bR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose
  let cR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose_spec.choose
  have haR_prop : ∀ j, aR j < (stageEntry j).R ∧ bR j < (stageEntry j).R ∧
      cR j < (stageEntry j).R ∧
      (isStageRG_R (stageEntry j).S (aR j) ∨
        aR j % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∧
      isStageRC_R (stageEntry j).S (bR j) ∧ isStageRC_R (stageEntry j).S (cR j) ∧
      (aR j + bR j + cR j) % (stageEntry j).R = n % (stageEntry j).R :=
    fun j ↦ (hR_ex j).choose_spec.choose_spec.choose_spec
  let gRes := crtStageQ (stageState (s + 1)).entries r₀ f₀ aR
  let tgt₁ := crtStageQ (stageState (s + 1)).entries c₁_39 c₁_48 bR
  let tgt₂ := crtStageQ (stageState (s + 1)).entries c₂_39 c₂_48 cR
  have hgRes_spec := crtStageQ_spec hQprev_prod ih.co r₀ f₀ aR
  have htgt₁_spec := crtStageQ_spec hQprev_prod ih.co c₁_39 c₁_48 bR
  have htgt₂_spec := crtStageQ_spec hQprev_prod ih.co c₂_39 c₂_48 cR
  have hg_valid : isBaseRG gRes ∧
      ((isFixRG gRes ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S gRes ∨
          gRes % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
       (gRes % 48001 = 6017 ∧ ∀ j ≤ s, isStageRG_R (stageEntry j).S gRes)) := by
    refine ⟨isBaseRG_of_modEq hgRes_spec.2.1 hr₀,
      Or.inl ⟨isFixRG_of_modEq hgRes_spec.2.2.1 hf₀, fun j hj ↦ ?_⟩⟩
    have hm := hgRes_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj)] at hm
    rcases (haR_prop j).2.2.2.1 with haRG | hagex
    · exact Or.inl (isStageRG_R_of_modEq ((stageEntry_spec j).R_eq ▸ hm) haRG)
    · right
      change gRes % (stageEntry j).R = aR j % (stageEntry j).R at hm
      exact hm.trans hagex
  obtain ⟨sub, hlen, hsub, _⟩ := sp.preB_find gRes hg_valid.1 hg_valid.2
  have hsub_pos : 0 < sub.length := by omega
  let g := sub[0]'hsub_pos
  have hg_props := hsub g (List.getElem_mem hsub_pos)
  have hg_B : g ∈ B_CE := stageEntry_preB_mem_B_CE hg_props.1
  have hg_base : isBaseRG g := (sp.preB_props g hg_props.1).2.2.1
  have h100g : 100 * g ≤ (stageEntry s).U := hg_props.2.2.1
  have hn20 : 2 ^ 20 ≤ n := sp.U_two20.trans hlo
  have hQsq : (1000 * (stageEntry s).Q) ^ 2 ≤ n := sp.U_Q_sq.trans hlo
  obtain ⟨c₁, hc₁_lo, hc₁_hi, hc₁_mod, hc₁_notB, hc₂_notB, hc₁_imp, hc₂_imp⟩ :=
    exists_good_c_pair_in_progression hn20 sp.Q_pos htgt₁_spec.1 hQsq
      (by omega : 1 ≤ 2 * n / 5) (by omega : 2 * n / 5 ≤ 49 * n / 100)
      (by omega : 49 * n / 100 + g ≤ n)
      (by omega : n ≤ 25 * (49 * n / 100 - 2 * n / 5))
      (fun _ hx ↦ B_CE_pos hx) (fun _ hx ↦ C_CE_pos hx) hB_cnt hC_diff
  let c₂ := n - g - c₁
  have hc_sum : g + c₁ + c₂ = n := by dsimp only [c₂]; omega
  have hc₁_ge_T0 : (stageEntry 0).T ≤ c₁ := by
    have hT0 := T0_mul_400_lt_U s
    omega
  have hc₂_ge_T0 : (stageEntry 0).T ≤ c₂ := by
    have hT0 := T0_mul_400_lt_U s
    dsimp only [c₂]
    omega
  have hQ := stageModQ_dvd s
  have hg_Q : g % (stageEntry s).Q = gRes % (stageEntry s).Q := hg_props.2.2.2
  have hc₁_Q : c₁ % (stageEntry s).Q = tgt₁ % (stageEntry s).Q :=
    hc₁_mod.trans (Nat.mod_eq_of_lt htgt₁_spec.1).symm
  have hg39 : g % 39 = r₀ % 39 := (crt_mod_of_dvd hQ.1 hg_Q).trans hgRes_spec.2.1
  have hc₁39 : c₁ % 39 = c₁_39 % 39 := (crt_mod_of_dvd hQ.1 hc₁_Q).trans htgt₁_spec.2.1
  have hc₂39 : c₂ % 39 = c₂_39 := mod_eq_of_add2_mod_eq (by decide) hc₂_39_lt hg39 hc₁39
    (by rw [hc_sum, ← hsum39])
  have hc₁_base39 : isBaseRC c₁ := by
    rw [isBaseRC_iff, hc₁39]
    rwa [isBaseRC_iff] at hc₁_39
  have hc₂_base39 : isBaseRC c₂ := by
    rw [isBaseRC_iff, hc₂39]
    rwa [isBaseRC_iff, Nat.mod_eq_of_lt hc₂_39_lt] at hc₂_39
  have hg48 : g % 48001 = f₀ % 48001 := (crt_mod_of_dvd hQ.2.1 hg_Q).trans hgRes_spec.2.2.1
  have hc₁48 : c₁ % 48001 = c₁_48 % 48001 := (crt_mod_of_dvd hQ.2.1 hc₁_Q).trans htgt₁_spec.2.2.1
  have hc₂48 : c₂ % 48001 = c₂_48 := mod_eq_of_add2_mod_eq (by decide) hc₂_48_lt hg48 hc₁48
    (by rw [hc_sum, ← hsum48])
  have hc₁48_le : c₁ % 48001 ≤ 4982 := by
    rw [hc₁48, Nat.mod_eq_of_lt hc₁_48_lt]
    rwa [isFixRCTrans_iff, Nat.mod_eq_of_lt hc₁_48_lt] at hc₁_48
  have hc₂48_le : c₂ % 48001 ≤ 4982 := by
    rw [hc₂48]
    rwa [isFixRCTrans_iff, Nat.mod_eq_of_lt hc₂_48_lt] at hc₂_48
  have hstageR : ∀ c : ℕ, c ≤ n → c % (stageEntry s).Q = tgt₁ % (stageEntry s).Q →
      ∀ j : ℕ, (stageEntry j).U ≤ c → isStageRC_R (stageEntry j).S c := by
    intro c hcn hcQ j hjU
    have hj_le : j ≤ s := by
      by_contra hgt
      push Not at hgt
      have h1 : (stageEntry (s + 1)).U ≤ (stageEntry j).U :=
        stageEntry_U_strictMono.monotone hgt
      omega
    have hpj := haR_prop j
    have hm := htgt₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at hm
    have hcR : c % (stageEntry j).R = bR j % (stageEntry j).R :=
      (crt_mod_of_dvd (hQ.2.2 j hj_le) hcQ).trans hm
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, hcR, Nat.mod_eq_of_lt hpj.2.1]
    have hrc := hpj.2.2.2.2.1
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, Nat.mod_eq_of_lt hpj.2.1] at hrc
    exact hrc
  have hc₂_stageR : ∀ j : ℕ, (stageEntry j).U ≤ c₂ → isStageRC_R (stageEntry j).S c₂ := by
    intro j hjU
    have hj_le : j ≤ s := by
      by_contra hgt
      push Not at hgt
      have h1 : (stageEntry (s + 1)).U ≤ (stageEntry j).U :=
        stageEntry_U_strictMono.monotone hgt
      dsimp only [c₂] at hjU
      omega
    have hpj := haR_prop j
    have hRj_pos := (stageEntry_spec j).R_pos
    have hRj_dvd := hQ.2.2 j hj_le
    have hgR : g % (stageEntry j).R = aR j % (stageEntry j).R := by
      have h1 := crt_mod_of_dvd hRj_dvd hg_Q
      have h2 := hgRes_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
      rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
      exact h1.trans h2
    have hc₁R : c₁ % (stageEntry j).R = bR j % (stageEntry j).R := by
      have h1 := crt_mod_of_dvd hRj_dvd hc₁_Q
      have h2 := htgt₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
      rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
      exact h1.trans h2
    have hc₂R : c₂ % (stageEntry j).R = cR j :=
      mod_eq_of_add2_mod_eq hRj_pos hpj.2.2.1 hgR hc₁R (by rw [hc_sum, ← hpj.2.2.2.2.2.2])
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, hc₂R]
    have hrc := hpj.2.2.2.2.2.1
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, Nat.mod_eq_of_lt hpj.2.2.1] at hrc
    exact hrc
  have hc₁_mem : c₁ ∈ C_CE := by
    rw [mem_C_CE_iff]
    exact ⟨hc₁_notB, hc₁_ge_T0, Or.inr ⟨hc₁_base39, le_trans hc₁48_le (by omega),
      fun _ _ _ ↦ hc₁48_le, hstageR c₁ (hc₁_hi.trans (by omega)) hc₁_Q⟩⟩
  have hc₂_mem : c₂ ∈ C_CE := by
    rw [mem_C_CE_iff]
    exact ⟨hc₂_notB, hc₂_ge_T0, Or.inr ⟨hc₂_base39, le_trans hc₂48_le (by omega),
      fun _ _ _ ↦ hc₂48_le, hc₂_stageR⟩⟩
  exact ⟨g, c₁, c₂, hg_B, hg_base, hc₁_imp hc₁_mem, hc₂_imp hc₂_mem, hc_sum⟩

private lemma exists_pre_add_two_C_of_16000 {C' : Set ℕ} {r n : ℕ}
    (hlo : 100 * (stageEntry r).U ≤ n) (hhi : n < (stageEntry (r + 1)).T)
    (h39 : n % 39 ≠ 29) (h48 : n % 48001 = 16000)
    (hnot_bp : ∀ i ≤ r, n % (stageEntry i).R ≠ 16 * (stageEntry i).S)
    (hB_cnt : prefixCount B_CE (n : ℝ) ≤ Nat.log 2 n + 1)
    (hC_diff : (prefixCount (C_CE \ C') (n : ℝ) : ℝ) ≤ 2 * (prefixCount B_CE (n : ℝ) : ℝ) ^ 2) :
    ∃ g c₁ c₂ : ℕ, g ∈ B_CE ∧ isBaseRG g ∧ c₁ ∈ C' ∧ c₂ ∈ C' ∧ g + c₁ + c₂ = n := by
  classical
  have sp := stageEntry_spec r
  have ih := stageStateInv (r + 1)
  have hQprev_prod : (stageEntry r).Q =
      39 * 48001 * ((stageState (r + 1)).entries.map StageEntry.R).prod := by
    rw [← stageState_Qprev_succ r, ih.Qprev_eq, ih.Pprod_eq]
  obtain ⟨r₀, c₁_39, c₂_39, _, hc₁_39_lt, hc₂_39_lt, hr₀, hc₁_39, hc₂_39, hsum39⟩ :=
    base_exists_RG_add_two_RC h39
  obtain ⟨c₁_48, c₂_48, hc₁_48_lt, hc₂_48_lt, hc₁_48, hc₂_48, hsum48⟩ := fix_gex_add_two_RC
  have hsum48' : (6017 + c₁_48 + c₂_48) % 48001 = n % 48001 := hsum48.trans h48.symm
  have hR_ex : ∀ j : ℕ, ∃ a c₁ c₂ : ℕ,
      a < (stageEntry j).R ∧ c₁ < (stageEntry j).R ∧ c₂ < (stageEntry j).R ∧
      (j ≤ r → isStageRG_R (stageEntry j).S a ∧ isStageRC_R (stageEntry j).S c₁ ∧
        isStageRC_R (stageEntry j).S c₂ ∧
        (a + c₁ + c₂) % (stageEntry j).R = n % (stageEntry j).R) := fun j ↦ by
    have spj := stageEntry_spec j
    have hS := spj.S_100
    have hR := spj.R_eq
    by_cases hj : j ≤ r
    · obtain ⟨a, ha, haRG, c₁, hc₁, c₂, hc₂, hrc₁, hrc₂, hsum⟩ :=
        stageR_RG_add_two_RC hS n (hR ▸ hnot_bp j hj)
      rw [← hR] at ha hc₁ hc₂ hsum
      exact ⟨a, c₁, c₂, ha, hc₁, hc₂, fun _ ↦ ⟨haRG, hrc₁, hrc₂, hsum⟩⟩
    · exact ⟨0, 0, 0, spj.R_pos, spj.R_pos, spj.R_pos, fun h ↦ absurd h hj⟩
  let aR : ℕ → ℕ := fun j ↦ (hR_ex j).choose
  let bR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose
  let cR : ℕ → ℕ := fun j ↦ (hR_ex j).choose_spec.choose_spec.choose
  have haR_prop : ∀ j ≤ r, aR j < (stageEntry j).R ∧ bR j < (stageEntry j).R ∧
      cR j < (stageEntry j).R ∧ isStageRG_R (stageEntry j).S (aR j) ∧
      isStageRC_R (stageEntry j).S (bR j) ∧ isStageRC_R (stageEntry j).S (cR j) ∧
      (aR j + bR j + cR j) % (stageEntry j).R = n % (stageEntry j).R :=
    fun j hj ↦
      let h := (hR_ex j).choose_spec.choose_spec.choose_spec
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 hj⟩
  let gRes := crtStageQ (stageState (r + 1)).entries r₀ 6017 aR
  let tgt₁ := crtStageQ (stageState (r + 1)).entries c₁_39 c₁_48 bR
  let tgt₂ := crtStageQ (stageState (r + 1)).entries c₂_39 c₂_48 cR
  have hgRes_spec := crtStageQ_spec hQprev_prod ih.co r₀ 6017 aR
  have htgt₁_spec := crtStageQ_spec hQprev_prod ih.co c₁_39 c₁_48 bR
  have htgt₂_spec := crtStageQ_spec hQprev_prod ih.co c₂_39 c₂_48 cR
  have hg_valid : isBaseRG gRes ∧
      ((isFixRG gRes ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S gRes ∨
          gRes % (stageEntry j).R = 6 * (stageEntry j).S + 17) ∨
       (gRes % 48001 = 6017 ∧ ∀ j ≤ r, isStageRG_R (stageEntry j).S gRes)) := by
    refine ⟨isBaseRG_of_modEq hgRes_spec.2.1 hr₀,
      Or.inr ⟨Eq.trans hgRes_spec.2.2.1 (Nat.mod_eq_of_lt (by decide)), fun j hj ↦ ?_⟩⟩
    have hm := hgRes_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj)] at hm
    exact isStageRG_R_of_modEq ((stageEntry_spec j).R_eq ▸ hm) (haR_prop j hj).2.2.2.1
  obtain ⟨sub, hlen, hsub, _⟩ := sp.preB_find gRes hg_valid.1 hg_valid.2
  have hsub_pos : 0 < sub.length := by omega
  let g := sub[0]'hsub_pos
  have hg_props := hsub g (List.getElem_mem hsub_pos)
  have hg_B : g ∈ B_CE := stageEntry_preB_mem_B_CE hg_props.1
  have hg_base : isBaseRG g := (sp.preB_props g hg_props.1).2.2.1
  have h100g : 100 * g ≤ (stageEntry r).U := hg_props.2.2.1
  have hUr_le_n : (stageEntry r).U ≤ n := by omega
  have hn20 : 2 ^ 20 ≤ n := sp.U_two20.trans hUr_le_n
  have hQsq : (1000 * (stageEntry r).Q) ^ 2 ≤ n := sp.U_Q_sq.trans hUr_le_n
  obtain ⟨c₁, hc₁_lo, hc₁_hi, hc₁_mod, hc₁_notB, hc₂_notB, hc₁_imp, hc₂_imp⟩ :=
    exists_good_c_pair_in_progression hn20 sp.Q_pos htgt₁_spec.1 hQsq
      (by omega : 1 ≤ 2 * n / 5) (by omega : 2 * n / 5 ≤ 49 * n / 100)
      (by omega : 49 * n / 100 + g ≤ n)
      (by omega : n ≤ 25 * (49 * n / 100 - 2 * n / 5))
      (fun _ hx ↦ B_CE_pos hx) (fun _ hx ↦ C_CE_pos hx) hB_cnt hC_diff
  let c₂ := n - g - c₁
  have hc_sum : g + c₁ + c₂ = n := by dsimp only [c₂]; omega
  have hc₁_Ur : (stageEntry r).U ≤ c₁ := by omega
  have hc₂_Ur : (stageEntry r).U ≤ c₂ := by dsimp only [c₂]; omega
  have hc₁_T0 : (stageEntry 0).T ≤ c₁ :=
    ((stageEntry_T_strictMono.monotone (Nat.zero_le r)).trans sp.T_le_U).trans hc₁_Ur
  have hc₂_T0 : (stageEntry 0).T ≤ c₂ :=
    ((stageEntry_T_strictMono.monotone (Nat.zero_le r)).trans sp.T_le_U).trans hc₂_Ur
  have hnot_trans : ∀ c, (stageEntry r).U ≤ c → c < (stageEntry (r + 1)).T →
      ∀ k : ℕ, (stageEntry k).T ≤ c → c < (stageEntry k).U → c % 48001 ≤ 4982 := by
    intro c hUc hcT k hkT hcUk
    exfalso
    rcases le_or_gt k r with hkr | hrk
    · have hkU : (stageEntry k).U ≤ (stageEntry r).U := stageEntry_U_strictMono.monotone hkr
      omega
    · have hkT_lo : (stageEntry (r + 1)).T ≤ (stageEntry k).T :=
        stageEntry_T_strictMono.monotone hrk
      omega
  have hQ := stageModQ_dvd r
  have hg_Q : g % (stageEntry r).Q = gRes % (stageEntry r).Q := hg_props.2.2.2
  have hc₁_Q : c₁ % (stageEntry r).Q = tgt₁ % (stageEntry r).Q :=
    hc₁_mod.trans (Nat.mod_eq_of_lt htgt₁_spec.1).symm
  have hg39 : g % 39 = r₀ % 39 := (crt_mod_of_dvd hQ.1 hg_Q).trans hgRes_spec.2.1
  have hc₁39 : c₁ % 39 = c₁_39 % 39 := (crt_mod_of_dvd hQ.1 hc₁_Q).trans htgt₁_spec.2.1
  have hc₂39 : c₂ % 39 = c₂_39 := mod_eq_of_add2_mod_eq (by decide) hc₂_39_lt hg39 hc₁39
    (by rw [hc_sum, ← hsum39])
  have hc₁_base39 : isBaseRC c₁ := by
    rw [isBaseRC_iff, hc₁39]
    rwa [isBaseRC_iff] at hc₁_39
  have hc₂_base39 : isBaseRC c₂ := by
    rw [isBaseRC_iff, hc₂39]
    rwa [isBaseRC_iff, Nat.mod_eq_of_lt hc₂_39_lt] at hc₂_39
  have hg48 : g % 48001 = 6017 :=
    (crt_mod_of_dvd hQ.2.1 hg_Q).trans
      (Eq.trans hgRes_spec.2.2.1 (Nat.mod_eq_of_lt (by decide)))
  have hc₁48 : c₁ % 48001 = c₁_48 % 48001 := (crt_mod_of_dvd hQ.2.1 hc₁_Q).trans htgt₁_spec.2.2.1
  have hc₂48 : c₂ % 48001 = c₂_48 := mod_eq_of_add2_mod_eq (by decide) hc₂_48_lt hg48 hc₁48
    (by rw [hc_sum, ← hsum48'])
  have hc₁48_le : c₁ % 48001 ≤ 5000 := by
    rw [hc₁48, Nat.mod_eq_of_lt hc₁_48_lt]
    rwa [isFixRC_iff, Nat.mod_eq_of_lt hc₁_48_lt] at hc₁_48
  have hc₂48_le : c₂ % 48001 ≤ 5000 := by
    rw [hc₂48]
    rwa [isFixRC_iff, Nat.mod_eq_of_lt hc₂_48_lt] at hc₂_48
  have hc₁_stageR : ∀ j : ℕ, (stageEntry j).U ≤ c₁ → isStageRC_R (stageEntry j).S c₁ := by
    intro j hjU
    have hj_le : j ≤ r := by
      by_contra hgt
      push Not at hgt
      have h1 : (stageEntry (r + 1)).T ≤ (stageEntry j).T := stageEntry_T_strictMono.monotone hgt
      have h2 := (stageEntry_spec j).T_le_U
      omega
    have hpj := haR_prop j hj_le
    have hm := htgt₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
    rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at hm
    have hcR : c₁ % (stageEntry j).R = bR j % (stageEntry j).R :=
      (crt_mod_of_dvd (hQ.2.2 j hj_le) hc₁_Q).trans hm
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, hcR, Nat.mod_eq_of_lt hpj.2.1]
    have hrc := hpj.2.2.2.2.1
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, Nat.mod_eq_of_lt hpj.2.1] at hrc
    exact hrc
  have hc₂_stageR : ∀ j : ℕ, (stageEntry j).U ≤ c₂ → isStageRC_R (stageEntry j).S c₂ := by
    intro j hjU
    have hj_le : j ≤ r := by
      by_contra hgt
      push Not at hgt
      have h1 : (stageEntry (r + 1)).T ≤ (stageEntry j).T := stageEntry_T_strictMono.monotone hgt
      have h2 := (stageEntry_spec j).T_le_U
      dsimp only [c₂] at hjU
      omega
    have hpj := haR_prop j hj_le
    have hRj_pos := (stageEntry_spec j).R_pos
    have hRj_dvd := hQ.2.2 j hj_le
    have hgR : g % (stageEntry j).R = aR j % (stageEntry j).R := by
      have h1 := crt_mod_of_dvd hRj_dvd hg_Q
      have h2 := hgRes_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
      rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
      exact h1.trans h2
    have hc₁R : c₁ % (stageEntry j).R = bR j % (stageEntry j).R := by
      have h1 := crt_mod_of_dvd hRj_dvd hc₁_Q
      have h2 := htgt₁_spec.2.2.2 j (ih.len.symm ▸ Nat.lt_succ_of_le hj_le)
      rw [ih.entries_eq j (Nat.lt_succ_of_le hj_le)] at h2
      exact h1.trans h2
    have hc₂R : c₂ % (stageEntry j).R = cR j :=
      mod_eq_of_add2_mod_eq hRj_pos hpj.2.2.1 hgR hc₁R (by rw [hc_sum, ← hpj.2.2.2.2.2.2])
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, hc₂R]
    have hrc := hpj.2.2.2.2.2.1
    rw [isStageRC_R_iff, ← (stageEntry_spec j).R_eq, Nat.mod_eq_of_lt hpj.2.2.1] at hrc
    exact hrc
  have hc₁_mem : c₁ ∈ C_CE := by
    rw [mem_C_CE_iff]
    exact ⟨hc₁_notB, hc₁_T0, Or.inr ⟨hc₁_base39, hc₁48_le,
      hnot_trans c₁ hc₁_Ur (by omega), hc₁_stageR⟩⟩
  have hc₂_mem : c₂ ∈ C_CE := by
    rw [mem_C_CE_iff]
    exact ⟨hc₂_notB, hc₂_T0, Or.inr ⟨hc₂_base39, hc₂48_le,
      hnot_trans c₂ hc₂_Ur (by dsimp only [c₂]; omega), hc₂_stageR⟩⟩
  exact ⟨g, c₁, c₂, hg_B, hg_base, hc₁_imp hc₁_mem, hc₂_imp hc₂_mem, hc_sum⟩

end Helpers

/-! ### 2. Case Split and Main Refutation Theorem -/

section CounterexampleProof

private lemma cStar_isStageC_R (i k : ℕ) :
    isStageC_R (stageEntry i).S (stageEntry k).cStar := by
  refine (C_CE_modR_cases i (cStar_mem_C_CE k)).resolve_left ?_
  rintro ⟨_, _, _⟩
  rcases lt_or_ge k i with hki | hik
  · have hT := (stageEntry_spec i).T_1000
    have h1 := (stageEntry_spec k).bStar_ge
    have h2 : (stageEntry k).bStar ≤ (stageState (k + 1)).lastB :=
      ((stageStateInv (k + 1)).cStar_bounds k (Nat.lt_succ_self k)).2.2.2.2.1
    have h3 : 100 * (stageState (k + 1)).lastB ≤ (stageEntry (k + 1)).T :=
      (stageEntry_spec (k + 1)).T_lastB
    have h4 : (stageEntry (k + 1)).T ≤ (stageEntry i).T :=
      stageEntry_T_strictMono.monotone hki
    omega
  · have h1 : (stageEntry i).U ≤ (stageEntry k).U := stageEntry_U_strictMono.monotone hik
    have h2 := (stageEntry_spec k).cStar_ge
    omega

private lemma three_sum_extract {S : Set ℕ} {a : Fin 3 → ℕ} (ha : ∀ i, a i ∈ S) {x n : ℕ}
    (hsum : a 0 + a 1 + a 2 = n) (hmem : ¬ (a 0 ≠ x ∧ a 1 ≠ x ∧ a 2 ≠ x)) :
    ∃ y z : ℕ, y ∈ S ∧ z ∈ S ∧ x + y + z = n := by
  by_cases h0 : a 0 = x
  · exact ⟨a 1, a 2, ha 1, ha 2, by rw [← h0]; exact hsum⟩
  · by_cases h1 : a 1 = x
    · exact ⟨a 0, a 2, ha 0, ha 2, by rw [← h1]; omega⟩
    · by_cases h2 : a 2 = x
      · exact ⟨a 0, a 1, ha 0, ha 1, by rw [← h2]; omega⟩
      · exact absurd ⟨h0, h1, h2⟩ hmem

private lemma not_bp_of_bStar_sum {j k t i y z n : ℕ} (hkj : k ≠ j)
    (hyB : y ∈ B_CE) (hy_mid : y ∈ (stageEntry t).midB) (hy48 : y % 48001 = 40000)
    (hz_eq : z = (stageEntry k).cStar) (heq : (stageEntry j).bStar + y + z = n) :
    n % (stageEntry i).R ≠ 16 * (stageEntry i).S := by
  have spi := stageEntry_spec i
  have hS := spi.S_100
  have hR := spi.R_eq
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hbR : (stageEntry j).bStar % (stageEntry i).R = 0 :=
      (stageEntry_spec j).bStar_modR_lt i hij
    have hzR : isStageC_R (stageEntry i).S z := hz_eq ▸ cStar_isStageC_R i k
    have hzA : isStageA_R (stageEntry i).S z := by rw [isStageA_R_iff]; exact Or.inr hzR
    rcases B_CE_modR_cases i hyB with hy_sm | hyB_R
    · have h0_sm : (stageEntry j).bStar % (48 * (stageEntry i).S + 1) < (stageEntry i).S / 10 := by
        rw [← hR, hbR]; omega
      rw [hR] at hy_sm ⊢
      rw [← heq]
      exact stageR_two_small_add_A_ne_bp hS h0_sm hy_sm hzA
    · rw [hR] at hbR ⊢
      rw [← heq]
      exact stageR_zero_add_B_add_C_ne_bp hS hbR hyB_R hzR
  · have hbR : (stageEntry i).bStar % (stageEntry i).R = 32 * (stageEntry i).S + 1 :=
      spi.bStar_modR
    have hST := spi.S_100T
    have hT2 := spi.T_two20
    have hz_mod : z % (stageEntry i).R ≤ (stageEntry i).S := by
      rcases lt_trichotomy k i with hki | rfl | hik
      · have h1 := (stageEntry_spec k).bStar_ge
        have h2 : (stageEntry k).bStar ≤ (stageState (k + 1)).lastB :=
          ((stageStateInv (k + 1)).cStar_bounds k (Nat.lt_succ_self k)).2.2.2.2.1
        have h3 : 100 * (stageState (k + 1)).lastB ≤ (stageEntry (k + 1)).T :=
          (stageEntry_spec (k + 1)).T_lastB
        have h4 : (stageEntry (k + 1)).T ≤ (stageEntry i).T :=
          stageEntry_T_strictMono.monotone hki
        have hz_lt : z < (stageEntry i).S := by omega
        have hz_ltR : z < (stageEntry i).R := by omega
        rw [Nat.mod_eq_of_lt hz_ltR]
        exact le_of_lt hz_lt
      · exact absurd rfl hkj
      · have hm := hz_eq ▸ (stageEntry_spec k).cStar_modR_lt i hik
        rw [hm]
        omega
    have hy_mod : y % (stageEntry i).R ≤ (stageEntry i).S ∨
        y % (stageEntry i).R = 40 * (stageEntry i).S := by
      rcases ((stageEntry_spec t).midB_props y hy_mid).2.2 with ⟨h0, _⟩ | ⟨a, _, _, haR, hneR⟩
      · exfalso; omega
      · rcases lt_or_ge t i with hti | hit
        · left
          have hy_blk : y ∈ stageBBlock t := by
            rw [stageBBlock_def]
            exact List.mem_append_right _ hy_mid
          have h100y := stageBBlock_lt_T_of_lt hti hy_blk
          have hy_lt : y < (stageEntry i).S := by omega
          have hy_ltR : y < (stageEntry i).R := by omega
          rw [Nat.mod_eq_of_lt hy_ltR]
          exact le_of_lt hy_lt
        · by_cases hia : i = a
          · exact Or.inr (hia ▸ haR)
          · left
            rw [hneR i hit hia]
            exact Nat.zero_le _
    have hmod_eq : n % (stageEntry i).R =
        (32 * (stageEntry i).S + 1 + y % (stageEntry i).R +
          z % (stageEntry i).R) % (stageEntry i).R := by
      rw [← heq, ← hbR]
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hR] at hmod_eq hz_mod hy_mod ⊢
    rw [hmod_eq]
    rcases hy_mod with hy_sm | hy_40
    · have hlt : 32 * (stageEntry i).S + 1 + y % (48 * (stageEntry i).S + 1) +
          z % (48 * (stageEntry i).S + 1) < 48 * (stageEntry i).S + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · rw [hy_40]
      have hsplit : 32 * (stageEntry i).S + 1 + 40 * (stageEntry i).S +
          z % (48 * (stageEntry i).S + 1) =
          (48 * (stageEntry i).S + 1) +
            (24 * (stageEntry i).S + z % (48 * (stageEntry i).S + 1)) := by omega
      rw [hsplit, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 24 * (stageEntry i).S +
          z % (48 * (stageEntry i).S + 1) < 48 * (stageEntry i).S + 1)]
      omega
  · have hb_blk : (stageEntry j).bStar ∈ stageBBlock j := by
      rw [stageBBlock_def]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    have h100b := stageBBlock_lt_T_of_lt hji hb_blk
    have hST := spi.S_100T
    have hT2 := spi.T_two20
    have hb_sm : (stageEntry j).bStar % (48 * (stageEntry i).S + 1) < (stageEntry i).S / 10 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hzR : isStageC_R (stageEntry i).S z := hz_eq ▸ cStar_isStageC_R i k
    have hzA : isStageA_R (stageEntry i).S z := by rw [isStageA_R_iff]; exact Or.inr hzR
    rcases B_CE_modR_cases i hyB with hy_sm | hyB_R
    · rw [hR] at hy_sm ⊢
      rw [← heq]
      exact stageR_two_small_add_A_ne_bp hS hb_sm hy_sm hzA
    · have hyA : isStageA_R (stageEntry i).S y := by rw [isStageA_R_iff]; exact Or.inl hyB_R
      rw [hR, ← heq]
      exact stageR_small_add_A_sq_ne_bp hS hb_sm hyA hzA

private lemma case_not_cStar_in_C'_ordered {C' : Set ℕ} (hC' : C' ⊆ C_CE) {j y z n : ℕ}
    (hcj_not : (stageEntry j).cStar ∉ C')
    (hT0 : (stageEntry 0).T ≤ n) (h39 : n % 39 ≠ 29)
    (hyA : y ∈ B_CE ∪ C') (hzA : z ∈ B_CE ∪ C')
    (hy48 : y % 48001 = 40000) (hz48 : z % 48001 = 39851)
    (heq : (stageEntry j).bStar + y + z = n)
    (hB_cnt : prefixCount B_CE (n : ℝ) ≤ Nat.log 2 n + 1)
    (hC_diff : (prefixCount (C_CE \ C') (n : ℝ) : ℝ) ≤ 2 * (prefixCount B_CE (n : ℝ) : ℝ) ^ 2) :
    n ∈ 3 • ((B_CE ∪ C') \ {(stageEntry j).bStar}) := by
  have hyB : y ∈ B_CE := by
    rcases hyA with hyB | hyC'
    · exact hyB
    · exfalso
      have hfix := C_CE_isFixCRes (hC' hyC')
      rw [isFixCRes_iff, isFixRC_iff] at hfix
      omega
  have hzC' : z ∈ C' := by
    rcases hzA with hzB | hzC'
    · exfalso
      have hfix := B_CE_isFixBRes hzB
      rw [isFixBRes_iff, isFixRG_iff] at hfix
      rcases hfix with (h | h | h | h | h | h | h) | h | h | h | h | h | h <;> omega
    · exact hzC'
  have hzC : z ∈ C_CE := hC' hzC'
  obtain ⟨t, hy_mid⟩ := B_CE_mod48_40000_eq_midB hyB hy48
  obtain ⟨k, hz_eq⟩ := C_CE_mod48_39851_eq_cStar hzC hz48
  have hkj : k ≠ j := fun h ↦ hcj_not (h ▸ hz_eq ▸ hzC')
  have hn48 : n % 48001 = 16000 := by
    rw [← heq, Nat.add_mod ((stageEntry j).bStar + y) z,
      Nat.add_mod (stageEntry j).bStar y, (stageEntry_spec j).bStar_mod48, hy48, hz48]
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_stage_interval hT0
  have hj_le_r : j ≤ r := by
    by_contra hrj
    push Not at hrj
    have hb_blk : (stageEntry j).bStar ∈ stageBBlock j := by
      rw [stageBBlock_def]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    have hTj_le_b := ((stageEntry_spec j).seg_bounds _ hb_blk).1
    have hT_mono : (stageEntry (r + 1)).T ≤ (stageEntry j).T :=
      stageEntry_T_strictMono.monotone hrj
    omega
  have hr_U : 100 * (stageEntry r).U ≤ n := by
    rcases eq_or_lt_of_le hj_le_r with rfl | hjr
    · have hb_ge := (stageEntry_spec j).bStar_ge
      have hc_ge := (stageEntry_spec j).cStar_ge
      omega
    · have hb_blk : (stageEntry j).bStar ∈ stageBBlock j := by
        rw [stageBBlock_def]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self))
      have h100b := stageBBlock_lt_T_of_lt hjr hb_blk
      have hrt_or_k : r ≤ t ∨ r ≤ k := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨htr, hkr⟩
        have hy_blk : y ∈ stageBBlock t := by
          rw [stageBBlock_def]
          exact List.mem_append_right _ hy_mid
        have h100y := stageBBlock_lt_T_of_lt htr hy_blk
        have h100z : 100 * z ≤ (stageEntry r).T := by
          have h1 := (stageEntry_spec k).bStar_ge
          have h2 : (stageEntry k).bStar ≤ (stageState (k + 1)).lastB :=
            ((stageStateInv (k + 1)).cStar_bounds k (Nat.lt_succ_self k)).2.2.2.2.1
          have h3 : 100 * (stageState (k + 1)).lastB ≤ (stageEntry (k + 1)).T :=
            (stageEntry_spec (k + 1)).T_lastB
          have h4 : (stageEntry (k + 1)).T ≤ (stageEntry r).T :=
            stageEntry_T_strictMono.monotone hkr
          omega
        have hTr_pos := (stageEntry_spec r).T_1000
        omega
      rcases hrt_or_k with hrt | hrk
      · have hy_ge := ((stageEntry_spec t).midB_props y hy_mid).1
        have hbt_ge := (stageEntry_spec t).bStar_ge
        have hct_ge := (stageEntry_spec t).cStar_ge
        have hUr_le : (stageEntry r).U ≤ (stageEntry t).U := stageEntry_U_strictMono.monotone hrt
        omega
      · have hck_ge := (stageEntry_spec k).cStar_ge
        have hUr_le : (stageEntry r).U ≤ (stageEntry k).U := stageEntry_U_strictMono.monotone hrk
        omega
  obtain ⟨g, c₁, c₂, hgB, hgRG, hc₁, hc₂, hsum⟩ :=
    exists_pre_add_two_C_of_16000 hr_U hr_hi h39 hn48
      (fun i _ ↦ not_bp_of_bStar_sum hkj hyB hy_mid hy48 hz_eq heq) hB_cnt hC_diff
  have hg_ne : g ≠ (stageEntry j).bStar := by
    intro hgb
    have hb39 := (stageEntry_spec j).bStar_mod39
    rw [isBaseRG_iff, hgb, hb39] at hgRG
    omega
  have hc₁_ne : c₁ ≠ (stageEntry j).bStar := fun h ↦
    Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ stageEntry_bStar_mem_B_CE j) (hC' hc₁)
  have hc₂_ne : c₂ ≠ (stageEntry j).bStar := fun h ↦
    Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ stageEntry_bStar_mem_B_CE j) (hC' hc₂)
  exact mem_nsmul_three_of_sum ⟨Or.inl hgB, hg_ne⟩ ⟨Or.inr hc₁, hc₁_ne⟩
    ⟨Or.inr hc₂, hc₂_ne⟩ hsum

private lemma case_not_cStar_in_C' {C' : Set ℕ} (hC' : C' ⊆ C_CE)
    (hbas : (B_CE ∪ C').IsAsymptoticBasisOfOrder 3)
    (hcnt : ∀ᶠ x : ℝ in Filter.atTop,
      (prefixCount (C_CE \ C') x : ℝ) ≤ 2 * (prefixCount B_CE x : ℝ) ^ 2)
    (j : ℕ) (hcj_not : (stageEntry j).cStar ∉ C') :
    ((B_CE ∪ C') \ {(stageEntry j).bStar}).IsAsymptoticBasisOfOrder 3 := by
  rw [Set.isAsymptoticBasisOfOrder_iff] at hbas ⊢
  obtain ⟨N₀, hN₀⟩ := hbas
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hcnt
  refine ⟨max N₀ (max (Nat.ceil X₀) (stageEntry 0).U), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hU0 : (stageEntry 0).U ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hT0 : (stageEntry 0).T ≤ n := (stageEntry_spec 0).T_le_U.trans hU0
  have hn_X₀ : X₀ ≤ (n : ℝ) := by
    have hceil : Nat.ceil X₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact (Nat.le_ceil X₀).trans (by exact_mod_cast hceil)
  have hC_diff := hX₀ (n : ℝ) hn_X₀
  have hB_cnt : prefixCount B_CE (n : ℝ) ≤ Nat.log 2 n + 1 :=
    prefixCount_le_of_four_mul_lt (by rw [b_CE_zero]; decide) b_CE_lacunary B_CE_def.symm n
  obtain ⟨a, ha, hasum⟩ := Set.mem_nsmul_iff_fin.mp (hN₀ n hn_N₀)
  rw [Fin.sum_univ_three] at hasum
  by_cases hno : a 0 ≠ (stageEntry j).bStar ∧ a 1 ≠ (stageEntry j).bStar ∧
      a 2 ≠ (stageEntry j).bStar
  · exact mem_nsmul_three_of_sum ⟨ha 0, hno.1⟩ ⟨ha 1, hno.2.1⟩ ⟨ha 2, hno.2.2⟩ hasum
  · obtain ⟨y, z, hyA, hzA, hb_sum⟩ := three_sum_extract ha hasum hno
    have hsub : B_CE ∪ C' ⊆ B_CE ∪ C_CE := Set.union_subset_union_right B_CE hC'
    have h39 : n % 39 ≠ 29 := by
      rw [← hb_sum]
      exact base_rb0_ne_29 (stageEntry_spec j).bStar_mod39
        (A_CE_isBaseARes (hsub hyA)) (A_CE_isBaseARes (hsub hzA))
    by_cases h48 : n % 48001 < 15964 ∨ 16000 < n % 48001
    · obtain ⟨g, c₁, c₂, hgB, hgRG, hc₁, hc₂, hsum⟩ :=
        exists_pre_add_two_C_of_non29_nonMiss hU0 h39 h48 hB_cnt hC_diff
      have hg_ne : g ≠ (stageEntry j).bStar := by
        intro hgb
        have hb39 := (stageEntry_spec j).bStar_mod39
        rw [isBaseRG_iff, hgb, hb39] at hgRG
        omega
      have hc₁_ne : c₁ ≠ (stageEntry j).bStar := fun h ↦
        Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ stageEntry_bStar_mem_B_CE j) (hC' hc₁)
      have hc₂_ne : c₂ ≠ (stageEntry j).bStar := fun h ↦
        Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ stageEntry_bStar_mem_B_CE j) (hC' hc₂)
      exact mem_nsmul_three_of_sum ⟨Or.inl hgB, hg_ne⟩ ⟨Or.inr hc₁, hc₁_ne⟩
        ⟨Or.inr hc₂, hc₂_ne⟩ hsum
    · have h48_mod : (32151 + y + z) % 48001 = n % 48001 := by
        rw [← hb_sum, Nat.add_mod ((stageEntry j).bStar + y) z,
          Nat.add_mod (stageEntry j).bStar y, (stageEntry_spec j).bStar_mod48]
        simp only [Nat.add_mod, Nat.mod_mod]
      have h48_lo : 15964 ≤ (32151 + y + z) % 48001 := by omega
      have h48_hi : (32151 + y + z) % 48001 ≤ 16000 := by omega
      have hyz := fix_rb_not_miss (A_CE_isFixARes (hsub hyA)) (A_CE_isFixARes (hsub hzA))
        h48_lo h48_hi
      rcases hyz with ⟨hy48, hz48⟩ | ⟨hy48, hz48⟩
      · exact case_not_cStar_in_C'_ordered hC' hcj_not hT0 h39 hyA hzA hy48 hz48 hb_sum
          hB_cnt hC_diff
      · exact case_not_cStar_in_C'_ordered hC' hcj_not hT0 h39 hzA hyA hz48 hy48
          (by rw [← hb_sum]; ring) hB_cnt hC_diff

private lemma case_all_cStar_in_C'_29_ordered {C' : Set ℕ} (hC' : C' ⊆ C_CE)
    (hc_all : ∀ k : ℕ, (stageEntry k).cStar ∈ C') {y z n : ℕ}
    (hyA : y ∈ B_CE ∪ C') (hzA : z ∈ B_CE ∪ C')
    (hy7 : y % 39 = 7) (hz15 : z % 39 = 15) (heq : 85 + y + z = n) :
    n ∈ 3 • ((B_CE ∪ C') \ {85}) := by
  have hyB : y ∈ B_CE := by
    rcases hyA with hyB | hyC'
    · exact hyB
    · exfalso
      have h39 := C_CE_isBaseCRes (hC' hyC')
      rw [isBaseCRes_iff, isBaseRC_iff] at h39
      omega
  have hzB : z ∈ B_CE := by
    rcases hzA with hzB | hzC'
    · exact hzB
    · exfalso
      have h39 := C_CE_isBaseCRes (hC' hzC')
      rw [isBaseCRes_iff, isBaseRC_iff] at h39
      omega
  obtain rfl : y = 85 := B_CE_mod39_7_eq_85 hyB hy7
  obtain ⟨k, rfl⟩ := B_CE_mod39_15_eq_g2 hzB hz15
  have hc_sum : 19 + 19 + (stageEntry k).cStar = n := by
    have hck := (stageEntry_spec k).cStar_eq
    omega
  have hc_ne : (stageEntry k).cStar ≠ 85 := fun h ↦
    Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ mem_B_CE_eightyfive) (hC' (hc_all k))
  exact mem_nsmul_three_of_sum ⟨Or.inl mem_B_CE_nineteen, by decide⟩
    ⟨Or.inl mem_B_CE_nineteen, by decide⟩ ⟨Or.inr (hc_all k), hc_ne⟩ hc_sum

private lemma case_all_cStar_in_C' {C' : Set ℕ} (hC' : C' ⊆ C_CE)
    (hbas : (B_CE ∪ C').IsAsymptoticBasisOfOrder 3)
    (hcnt : ∀ᶠ x : ℝ in Filter.atTop,
      (prefixCount (C_CE \ C') x : ℝ) ≤ 2 * (prefixCount B_CE x : ℝ) ^ 2)
    (hc_all : ∀ k : ℕ, (stageEntry k).cStar ∈ C') :
    ((B_CE ∪ C') \ {85}).IsAsymptoticBasisOfOrder 3 := by
  rw [Set.isAsymptoticBasisOfOrder_iff] at hbas ⊢
  obtain ⟨N₀, hN₀⟩ := hbas
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hcnt
  refine ⟨max N₀ (max (Nat.ceil X₀) (stageEntry 0).U), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hU0 : (stageEntry 0).U ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_X₀ : X₀ ≤ (n : ℝ) := by
    have hceil : Nat.ceil X₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact (Nat.le_ceil X₀).trans (by exact_mod_cast hceil)
  have hC_diff := hX₀ (n : ℝ) hn_X₀
  have hB_cnt : prefixCount B_CE (n : ℝ) ≤ Nat.log 2 n + 1 :=
    prefixCount_le_of_four_mul_lt (by rw [b_CE_zero]; decide) b_CE_lacunary B_CE_def.symm n
  obtain ⟨a, ha, hasum⟩ := Set.mem_nsmul_iff_fin.mp (hN₀ n hn_N₀)
  rw [Fin.sum_univ_three] at hasum
  by_cases hno : a 0 ≠ 85 ∧ a 1 ≠ 85 ∧ a 2 ≠ 85
  · exact mem_nsmul_three_of_sum ⟨ha 0, hno.1⟩ ⟨ha 1, hno.2.1⟩ ⟨ha 2, hno.2.2⟩ hasum
  · obtain ⟨y, z, hyA, hzA, h85_sum⟩ := three_sum_extract ha hasum hno
    have hsub : B_CE ∪ C' ⊆ B_CE ∪ C_CE := Set.union_subset_union_right B_CE hC'
    by_cases h39 : n % 39 = 29
    · have hyz := base_r0_eq_29 (by decide : 85 % 39 = 7)
        (A_CE_isBaseARes (hsub hyA)) (A_CE_isBaseARes (hsub hzA)) (by rw [h85_sum]; exact h39)
      rcases hyz with ⟨hy7, hz15⟩ | ⟨hy15, hz7⟩
      · exact case_all_cStar_in_C'_29_ordered hC' hc_all hyA hzA hy7 hz15 h85_sum
      · exact case_all_cStar_in_C'_29_ordered hC' hc_all hzA hyA hz7 hy15 (by rw [← h85_sum]; ring)
    · have h48 := fix_85_not_miss (A_CE_isFixARes (hsub hyA)) (A_CE_isFixARes (hsub hzA))
      rw [h85_sum] at h48
      obtain ⟨g, c₁, c₂, hgB, hgRG, hc₁, hc₂, hsum⟩ :=
        exists_pre_add_two_C_of_non29_nonMiss hU0 h39 h48 hB_cnt hC_diff
      have hg_ne : g ≠ 85 := by
        intro hgb
        rw [isBaseRG_iff, hgb] at hgRG
        omega
      have hc₁_ne : c₁ ≠ 85 := fun h ↦
        Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ mem_B_CE_eightyfive) (hC' hc₁)
      have hc₂_ne : c₂ ≠ 85 := fun h ↦
        Set.disjoint_left.mp B_CE_C_CE_disjoint (h ▸ mem_B_CE_eightyfive) (hC' hc₂)
      exact mem_nsmul_three_of_sum ⟨Or.inl hgB, hg_ne⟩ ⟨Or.inr hc₁, hc₁_ne⟩
        ⟨Or.inr hc₂, hc₂_ne⟩ hsum

/-- **Source Erratum Refutation (`Chenyang20260908.tex:122–169`, `line 149`)**:
Literal Lemma 1 (`ErdosNathansonHypotheses`) fails for `h = 3`, `B = B_CE`, `C = C_CE`, `b = b_CE`,
`δ = 1 / 10` because branch `(4)(a)` omits the requirement of infinitely many distinct `c ∈ C`. -/
theorem exists_counterexample_erdos_nathanson :
    ∃ (h : ℕ) (B C : Set ℕ) (b : ℕ → ℕ) (δ : ℝ),
      ErdosNathansonHypotheses h B C b δ ∧
      ¬ ∃ C' ⊆ C, (B ∪ C').IsMinAsymptoticBasisOfOrder h ∧
        ∀ᶠ x : ℝ in Filter.atTop,
          (prefixCount (C \ C') x : ℝ) ≤ 2 * (prefixCount B x : ℝ) ^ (h - 1) := by
  refine ⟨3, B_CE, C_CE, b_CE, 1 / 10, erdosNathansonHypotheses_CE, ?_⟩
  rintro ⟨C', hC', hmin, hcnt⟩
  by_cases hc_miss : ∃ j : ℕ, (stageEntry j).cStar ∉ C'
  · obtain ⟨j, hcj⟩ := hc_miss
    have hbas_del := case_not_cStar_in_C' hC' hmin.1 hcnt j hcj
    exact hmin.not_isAsymptoticBasisOfOrder_diff_singleton
      (Or.inl (stageEntry_bStar_mem_B_CE j)) hbas_del
  · push Not at hc_miss
    have hbas_del := case_all_cStar_in_C' hC' hmin.1 hcnt hc_miss
    exact hmin.not_isAsymptoticBasisOfOrder_diff_singleton
      (Or.inl mem_B_CE_eightyfive) hbas_del

end CounterexampleProof

end Papers.arxiv_2609_08706

end
