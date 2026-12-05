module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.ExpansionDensity

/-!
# Worked Introductory Examples and Complete `(1, h)` Chain Classifications

This module formalizes:

* Section 1.1 Lucas sequence example `(g, h) = (1, 1), (G 0, G 1) = (1, 3)` (`rCard = 7` at
  `X = 10`, limiting ratio `(2 φ + 1) / (3 φ + 1)`).
* Section 2.2 odd-sequence illustration `G k = 2 k + 1` under binary expansions `(g, h) = (1, 2)`.
* Section 4.2 `exm:(81,5)` (`g = 7, h = 1`, `(49, 1)` non-unique vs `(49, 2)` unique).
* Sections 4.5–4.6 & 5.3: complete classification of `vPrefixFinset 1 h G` for all `2 ≤ h` and
  `G ∈ HClass 1 h`, establishing Parts (2) and (3) of `thm:main-2`.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Part 1: Section 1.1 Lucas Example, Section 2.2 Odd Sequence, and `exm:(81,5)` -/

/-- Helper proving `toColex ε < toColex (Finsupp.single 0 t₁ + (lub (Eo g h))^[n] (tailTuple ε))`
whenever `0 < g`, `0 < h`, `ε ∈ E g h`, and `1 ≤ n`. -/
theorem toColex_lt_single_zero_add_iterate_lub_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) {n : ℕ} (hn : 1 ≤ n) (t₁ : ℕ) :
    toColex ε < toColex (Finsupp.single 0 t₁ + (lub (Eo g h))^[n] (tailTuple ε)) := by
  let τ := tailTuple ε
  have hlt_eo : ∀ m ≥ 1, toColex τ < toColex ((lub (Eo g h))^[m] τ) := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero => simpa using lt_lub_eo hg hh τ
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact lt_trans (ih (by omega)) (lt_lub_eo hg hh _)
  have hη_eo : (lub (Eo g h))^[n] τ ∈ Eo g h := iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε) n
  have hη0 : ((lub (Eo g h))^[n] τ) 0 = 0 := (mem_eo_iff.mp hη_eo).2
  have hτ0 : τ 0 = 0 := tailTuple_zero_apply ε
  obtain ⟨m, hm, hgt⟩ := toColex_lt_iff.mp (hlt_eo n hn)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    rw [hτ0, hη0] at hm; exact lt_irrefl _ hm
  refine toColex_lt_iff.mpr ⟨m, ?_, fun k hk ↦ ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simpa [τ] using hm
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa [τ] using hgt (j + 1) hk

/-- For the shifted Lucas sequence `G = recSeq 1 1 1 3` (`(1, 3, 4, 7, 11, ...)`), the expandable
positive integers `≤ 10` under the Zeckendorf rule `E 1 1` are `{1, 3, 4, 5, 7, 8, 10}`, giving
`rCard 1 1 G 10 = 7`, and the limiting ratio is `(2 φ + 1) / (3 φ + 1)` where
`φ = charRootAlpha 1 1 = (1 + √5) / 2`. -/
theorem lucas_example_1_3 :
    let G := recSeq 1 1 1 3
    InHClass 1 1 G ∧
      HasUniqueExpansion 1 1 G ∧
      RSet 1 1 G ∩ Set.Iic 10 = ({1, 3, 4, 5, 7, 8, 10} : Finset ℕ) ∧
      rCard 1 1 G 10 = 7 ∧
      charRootAlpha 1 1 = (1 + Real.sqrt 5) / 2 ∧
      ratioFun 1 1 1 3 = (2 * charRootAlpha 1 1 + 1) / (3 * charRootAlpha 1 1 + 1) := by
  dsimp only
  have h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hnprm : (1, 3) ∈ NprmSet := mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩
  have hG : InHClass 1 1 (recSeq 1 1 1 3) := (inHClass_recSeq_iff h1).mpr ⟨hnprm, by omega⟩
  have huniq : HasUniqueExpansion 1 1 (recSeq 1 1 1 3) :=
    (main_theorem_1 h1 h1 hG).2.2.1 (.inl (by rw [recSeq_zero, recSeq_one]; omega))
  have hg0 : recSeq 1 1 1 3 0 = 1 := recSeq_zero 1 1 1 3
  have hg1 : recSeq 1 1 1 3 1 = 3 := recSeq_one 1 1 1 3
  have hg2 : recSeq 1 1 1 3 2 = 4 := by rw [recSeq_add_two, hg1, hg0]
  have hg3 : recSeq 1 1 1 3 3 = 7 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, recSeq_add_two, hg2, hg1]
  have hg4 : recSeq 1 1 1 3 4 = 11 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, recSeq_add_two, hg3, hg2]
  have hG_ge : ∀ k ≥ 4, 11 ≤ recSeq 1 1 1 3 k := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    induction m with
    | zero => exact hg4.ge
    | succ m ih =>
      have hpos : 0 < recSeq 1 1 1 3 (m + 3) := (inHClass_def.mp hG).1 (m + 3)
      have hstep := recSeq_add_two 1 1 1 3 (m + 3)
      have hih := ih (by omega)
      rw [show m + 1 + 4 = (m + 3) + 2 from by omega, hstep, show m + 3 + 1 = m + 4 from by omega]
      omega
  have hev4 : ∀ (ε : ℕ →₀ ℕ), ord ε ≤ 4 →
      evalSeq (recSeq 1 1 1 3) ε = ε 0 * 1 + ε 1 * 3 + ε 2 * 4 + ε 3 * 7 := by
    intro ε hord
    rw [evalSeq_eq_sum_range hord]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg0, hg1, hg2, hg3]
  have hset : RSet 1 1 (recSeq 1 1 1 3) ∩ Set.Iic 10 = ({1, 3, 4, 5, 7, 8, 10} : Finset ℕ) := by
    ext n
    simp only [Set.mem_inter_iff, mem_rSet_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hn0, ε, hε, rfl⟩, hle⟩
      obtain ⟨h01, hadj⟩ := mem_e_golden_iff.mp hε
      have hord : ord ε ≤ 4 := by
        by_contra hgt
        have hne : ε ≠ 0 := ord_pos_iff.mp (by omega)
        have hm1 : 1 ≤ ε (ord ε - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
        have h11 : 11 ≤ recSeq 1 1 1 3 (ord ε - 1) := hG_ge (ord ε - 1) (by omega)
        rw [evalSeq_eq_sum_range (le_refl (ord ε))] at hle
        have hle_sum := Finset.single_le_sum (f := fun k ↦ ε k * recSeq 1 1 1 3 k)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : ord ε - 1 < ord ε))
        have hmul : 11 ≤ ε (ord ε - 1) * recSeq 1 1 1 3 (ord ε - 1) := by nlinarith
        omega
      rw [hev4 ε hord] at hn0 hle ⊢
      have b0 := h01 0; have b1 := h01 1; have b2 := h01 2; have b3 := h01 3
      have a0 : ε 0 = 1 → ε 1 = 0 := hadj 0
      have a1 : ε 1 = 1 → ε 2 = 0 := hadj 1
      have a2 : ε 2 = 1 → ε 3 = 0 := hadj 2
      rcases (by omega : ε 0 = 0 ∨ ε 0 = 1) with e0 | e0 <;>
        rcases (by omega : ε 1 = 0 ∨ ε 1 = 1) with e1 | e1 <;>
        rcases (by omega : ε 2 = 0 ∨ ε 2 = 1) with e2 | e2 <;>
        rcases (by omega : ε 3 = 0 ∨ ε 3 = 1) with e3 | e3 <;> omega
    · have mk_wit : ∀ (a b c d v : ℕ), a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 →
          (a = 1 → b = 0) → (b = 1 → c = 0) → (c = 1 → d = 0) →
          a * 1 + b * 3 + c * 4 + d * 7 = v → 0 < v → v ≤ 10 →
          (0 < v ∧ ∃ ε ∈ E 1 1, evalSeq (recSeq 1 1 1 3) ε = v) ∧ v ≤ 10 := by
        intro a b c d v ha hb hc hd hab hbc hcd hsum hv0 hv10
        refine ⟨⟨hv0, ofList [a, b, c, d], mem_e_golden_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩,
          hv10⟩
        · rcases k with _ | _ | _ | _ | k <;> simp_all
        · rcases k with _ | _ | _ | _ | k <;> simp_all
        · rw [hev4 _ ((ord_ofList_le [a, b, c, d]).trans (by simp))]
          simpa using hsum
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact mk_wit 1 0 0 0 1 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 0 1 0 0 3 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 0 0 1 0 4 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 1 0 1 0 5 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 0 0 0 1 7 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 1 0 0 1 8 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk_wit 0 1 0 1 10 (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hcard : rCard 1 1 (recSeq 1 1 1 3) 10 = 7 := by
    rw [rCard_def, hset, Set.ncard_coe_finset]; decide
  have hphi : charRootAlpha 1 1 = (1 + Real.sqrt 5) / 2 := by
    rw [charRootAlpha_one 1]; norm_num
  have hrat : ratioFun 1 1 1 3 = (2 * charRootAlpha 1 1 + 1) / (3 * charRootAlpha 1 1 + 1) := by
    rw [(ratioFun_eq_pConst h1 h1 hnprm (by omega)).1,
      (uniqueExpansion_iff_vCountByLen_eq_zero h1 h1 hG).2.mp huniq, rConst_def, hg0, hg1]
    norm_num
  exact ⟨hG, huniq, hset, hcard, hphi, hrat⟩

/-- The sequence `oddSeq k = 2 * k + 1` of odd positive integers (`1, 3, 5, 7, 9, ...`). -/
def oddSeq (k : ℕ) : ℕ :=
  2 * k + 1

/-- Under the binary expansion rule `(g, h) = (1, 2)`, `oddSeq` fails unique expansion (`1 + 3 + 5 =
9 = oddSeq 4`) and expands every positive integer except `2`. -/
theorem oddSeq_binary_illustration :
    ofList [1, 1, 1] ∈ E 1 2 ∧
      ofList [0, 0, 0, 0, 1] ∈ E 1 2 ∧
      evalSeq oddSeq (ofList [1, 1, 1]) = evalSeq oddSeq (ofList [0, 0, 0, 0, 1]) ∧
      ¬ HasUniqueExpansion 1 2 oddSeq ∧
      RSet 1 2 oddSeq = {n : ℕ | 0 < n ∧ n ≠ 2} := by
  have hbin : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 1) → ofList l ∈ E 1 2 := fun l hl ↦ by
    rw [show (1 : ℕ) = 2 - 1 from rfl, mem_e_base_h_iff (by omega)]
    intro k
    rw [ofList_apply, List.getD_eq_getElem?_getD]
    cases hget : l[k]? with
    | none => simp
    | some v => simp [hl v (List.mem_of_getElem? hget)]
  have he1 : ofList [1, 1, 1] ∈ E 1 2 := hbin [1, 1, 1] (by simp)
  have he2 : ofList [0, 0, 0, 0, 1] ∈ E 1 2 := hbin [0, 0, 0, 0, 1] (by simp)
  have heval : evalSeq oddSeq (ofList [1, 1, 1]) = evalSeq oddSeq (ofList [0, 0, 0, 0, 1]) := by
    rw [evalSeq_eq_sum_range (ord_ofList_le [1, 1, 1]),
      evalSeq_eq_sum_range (ord_ofList_le [0, 0, 0, 0, 1])]
    simp only [List.length_cons, List.length_nil]
    simp [Finset.sum_range_succ, oddSeq]
  have hnot_uniq : ¬ HasUniqueExpansion 1 2 oddSeq := by
    intro huniq
    have heq := (hasUniqueExpansion_def.mp huniq) he1 he2 heval
    have h0 := congrArg (· 0) heq
    simp at h0
  refine ⟨he1, he2, heval, hnot_uniq, Set.ext fun n ↦ ?_⟩
  simp only [mem_rSet_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hn, ε, hε, hev⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn_pos, hne2⟩ ↦ ⟨hn_pos, ?_⟩⟩
  · rintro rfl
    have hle1 : ∀ k, ε k ≤ 1 := by
      simpa using (mem_e_base_h_iff (h := 2) (by omega)).mp hε
    have hord : ord ε ≤ 1 := by
      by_contra hgt
      have hne : ε ≠ 0 := ord_pos_iff.mp (by omega)
      have hm1 : 1 ≤ ε (ord ε - 1) := Nat.pos_of_ne_zero (ne_zero_ord_sub_one hne)
      have h3 : 3 ≤ oddSeq (ord ε - 1) := by dsimp [oddSeq]; omega
      rw [evalSeq_eq_sum_range (le_refl (ord ε))] at hev
      have hle_s := Finset.single_le_sum (f := fun k ↦ ε k * oddSeq k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega : ord ε - 1 < ord ε))
      have : 3 ≤ ε (ord ε - 1) * oddSeq (ord ε - 1) := by nlinarith
      omega
    rw [evalSeq_eq_sum_range hord] at hev
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, oddSeq] at hev
    have := hle1 0; omega
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk2 : 2 ≤ k := by omega
      let ε := Finsupp.single 0 1 + Finsupp.single (k - 1) 1
      have hε : ε ∈ E 1 2 := by
        rw [show (1 : ℕ) = 2 - 1 from rfl, mem_e_base_h_iff (by omega)]
        intro j; simp only [ε, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs with h1 h2 <;> omega
      refine ⟨ε, hε, ?_⟩
      simp [ε, evalSeq_add, evalSeq_single, oddSeq]; omega
    · refine ⟨Finsupp.single k 1, mem_e_single Nat.zero_lt_one Nat.zero_lt_two, ?_⟩
      simp [evalSeq_single, oddSeq]

/-- Worked `g`-golden example `exm:(81,5)`: for any `2 ≤ g`, `recSeq g 1 (g ^ 2) 1` fails unique
expansion via `g * G 0 = g * G 1 + (g - 1) * G 2`, whereas for `g = 7`, `recSeq 7 1 49 2` satisfies
`7 * (ellZero 7 1 G + 1) + 1 < 49` and therefore has the unique expansion property. -/
theorem example_seven_golden_49 :
    (∀ g ≥ 2,
      ofList [g] ∈ E g 1 ∧ ofList [0, g, g - 1] ∈ E g 1 ∧
        evalSeq (recSeq g 1 (g ^ 2) 1) (ofList [g]) =
          evalSeq (recSeq g 1 (g ^ 2) 1) (ofList [0, g, g - 1]) ∧
        ¬ HasUniqueExpansion g 1 (recSeq g 1 (g ^ 2) 1)) ∧
    InHClass 7 1 (recSeq 7 1 49 2) ∧
    (7 : ℝ) * (ellZero 7 1 (recSeq 7 1 49 2) + 1) + 1 < 49 ∧
    HasUniqueExpansion 7 1 (recSeq 7 1 49 2) := by
  have hnprm : (49, 2) ∈ NprmSet := mem_nprmSet_iff.mpr ⟨by omega, by omega, by decide⟩
  have hG49 : InHClass 7 1 (recSeq 7 1 49 2) :=
    (inHClass_recSeq_iff (by omega)).mpr ⟨hnprm, by omega⟩
  refine ⟨fun g hg2 ↦ ?_, hG49, ?_, ?_⟩
  · have hg : 0 < g := by omega
    have hh : 0 < (1 : ℕ) := Nat.zero_lt_one
    have he1 : ofList [g] ∈ E g 1 := by
      have heq : ofList [g] = prependList [g] 0 := by ext k; cases k <;> simp
      rw [heq]; exact mem_e_iff.mpr (.inr (prependList_mem_em (zero_mem_ep hg hh)))
    have he2 : ofList [0, g, g - 1] ∈ E g 1 :=
      mem_e_iff.mpr (.inl ((ofList_mem_ep_iff hg hh _).mpr
        (isEpList_cons_pair hh (isEpList_cons_single (by omega) .nil))))
    have hev : evalSeq (recSeq g 1 (g ^ 2) 1) (ofList [g]) =
        evalSeq (recSeq g 1 (g ^ 2) 1) (ofList [0, g, g - 1]) := by
      rw [evalSeq_eq_sum_range (ord_ofList_le [g]),
        evalSeq_eq_sum_range (ord_ofList_le [0, g, g - 1])]
      have hr2 : recSeq g 1 (g ^ 2) 1 2 = g + g ^ 2 := by
        rw [recSeq_add_two, recSeq_one, recSeq_zero]; ring
      simp only [List.length_cons, List.length_nil]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ofList_apply,
        List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, recSeq_zero, recSeq_one, hr2]
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]; ring
    refine ⟨he1, he2, hev, fun huniq ↦ ?_⟩
    have h0 := congrArg (· 0) ((hasUniqueExpansion_def.mp huniq) he1 he2 hev)
    simp at h0; omega
  · rw [ellZero_def, recSeq_zero, recSeq_one]; norm_num
  · refine (main_theorem_1 (by omega) (by omega) hG49).2.2.2.2 (by omega) (.inl ?_)
    rw [ellZero_def, recSeq_zero, recSeq_one]; norm_num

/-! ### Part 2: Complete Classification for `(g, h) = (1, h)` (`2 ≤ h`) & `thm:main-2` (2), (3) -/

/-- For `(g, h) = (1, h)` with `2 ≤ h` and `G ∈ HClass 1 h`:
* if `G 1 ≠ 1` or `1 + h < G 0`, `G` has the unique expansion property (`vPrefixFinset 1 h G = ∅`);
* if `G 1 = 1` and `2 ≤ G 0 ≤ 1 + h`, `vPrefixFinset 1 h G = (Finset.range (h + 2 - G 0)).image
  (fun b ↦ [1, b, 1])`. -/
theorem vPrefixFinset_one_h {h : ℕ} (hh2 : 2 ≤ h) {G : ℕ → ℕ} (hG : InHClass 1 h G) :
    ((G 1 ≠ 1 ∨ 1 + h < G 0) → HasUniqueExpansion 1 h G) ∧
      (G 1 = 1 → G 0 ≤ 1 + h →
        vPrefixFinset 1 h G = (Finset.range (h + 2 - G 0)).image (fun b ↦ [1, b, 1])) := by
  have hg : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hh : 0 < h := by omega
  obtain ⟨hpos, hrec, hne01, hcop⟩ := inHClass_def.mp hG
  have huniq_out : (G 1 ≠ 1 ∨ 1 + h < G 0) → HasUniqueExpansion 1 h G := by
    intro hout
    by_contra hnot
    obtain ⟨v, hv⟩ :=
      Finset.nonempty_iff_ne_empty.mpr ((vPrefixFinset_eq_empty_iff hg hh hG).not.mpr hnot)
    have hmem := (mem_vPrefixFinset_iff hg hh).mp hv
    simp only [show ¬ h ≤ 1 by omega, ↓reduceIte] at hmem
    obtain ⟨hform, hcol⟩ := hmem
    obtain ⟨δ, hδ, hlt, heq⟩ := (hasCollision_def 1 h G (ofList v)).mp hcol
    have hvE := (isVChainForm_props hform).1
    have hv_e : ofList v ∈ E 1 h := by
      simpa using prependList_mem_e_of_isEList hvE (zero_mem_ep hg hh)
    obtain ⟨n, γ, _, _, _, hm_pos, _, _, hw_eval, _, hd_eq_w⟩ :=
      (initial_values_iff hg hh hG hv_e hδ hlt).mp heq
    have hb := ell_bounds hg hh hG hv_e hδ hlt heq hm_pos hw_eval
    obtain ⟨hz, _, _⟩ := hb.2.2.2.2.2.2.2 (by omega)
    have hm_le := countG2_le_of_countHG1_eq_zero hg hh γ hz
    have hwt : pathWeight 1 h G γ = countG2 γ * G 1 := by rw [pathWeight_eq, hz]; ring
    have hv0_le : (ofList v) 0 ≤ 1 := by
      rcases (isVChainForm_def 1 h v).mp hform with
        ⟨a, b, ha, _, _, rfl⟩ | ⟨a, b, ha, _, _, rfl⟩ <;> simpa using ha
    have hpos_wt : 0 < pathWeight 1 h G γ := by rw [hwt]; exact Nat.mul_pos hm_pos (hpos 1)
    have h0lt : δ 0 < (ofList v) 0 := by
      by_contra hge
      rw [show (ofList v) 0 - δ 0 = 0 by omega, zero_mul] at hd_eq_w; omega
    have hv0_eq : (ofList v) 0 = 1 ∧ δ 0 = 0 := by omega
    rw [hv0_eq.1, hv0_eq.2, Nat.sub_zero, one_mul, hwt] at hd_eq_w
    have hG1_eq : G 1 = 1 :=
      Nat.Coprime.eq_one_of_dvd hcop.symm ⟨_, hd_eq_w.trans (mul_comm _ _)⟩
    rw [hG1_eq, mul_one] at hd_eq_w
    rcases hout with hne1 | hgt
    · exact hne1 hG1_eq
    · omega
  refine ⟨huniq_out, fun hG1 hG0_le ↦ ?_⟩
  have hG0_ge2 : 2 ≤ G 0 := by have := hpos 0; omega
  ext v
  rw [mem_vPrefixFinset_iff hg hh]
  simp only [show ¬ h ≤ 1 by omega, ↓reduceIte, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hform, hcol⟩
    obtain ⟨δ, hδ, hlt, heq⟩ := (hasCollision_def 1 h G (ofList v)).mp hcol
    have hvE := (isVChainForm_props hform).1
    have hv_e : ofList v ∈ E 1 h := by
      simpa using prependList_mem_e_of_isEList hvE (zero_mem_ep hg hh)
    obtain ⟨n, γ, _, hn_eq, hlen, hm_pos, _, _, hw_eval, _, hd_eq_w⟩ :=
      (initial_values_iff hg hh hG hv_e hδ hlt).mp heq
    have hb := ell_bounds hg hh hG hv_e hδ hlt heq hm_pos hw_eval
    obtain ⟨hz, _, _⟩ := hb.2.2.2.2.2.2.2 (by omega)
    have hlen' := pathLength_eq_countG2_add_countHG1 γ
    rw [hlen, hz, add_zero] at hlen'
    have hwt : pathWeight 1 h G γ = n := by rw [pathWeight_eq, ← hlen', hz, hG1]; ring
    rcases (isVChainForm_def 1 h v).mp hform with
      ⟨a, b, ha, hb_lt, _, rfl⟩ | ⟨a, b, ha, hb_lt, _, rfl⟩
    · exfalso
      obtain rfl : b = 0 := by omega
      have h0lt : δ 0 < (ofList [a, 0]) 0 := by
        by_contra hge
        rw [show (ofList [a, 0]) 0 - δ 0 = 0 by omega, zero_mul, hwt] at hd_eq_w; omega
      obtain ⟨rfl, hδ0⟩ : a = 1 ∧ δ 0 = 0 := by simp at h0lt; omega
      have hn_G0 : G 0 = n := by simpa [hδ0, hwt] using hd_eq_w
      have hsc := shortChain_iterate_eq hg hh (zero_mem_ep hg hh)
      have ht : tailTuple (ofList [1, 0]) = prependList [0, 0] 0 := by
        ext k; cases k <;> simp [tailTuple_def]
      have hit1 : (lub (Eo 1 h))^[1] (tailTuple (ofList [1, 0])) = prependList [0, 1] 0 := by
        rw [ht]; exact (hsc.2 1 le_rfl).1
      have hEm1 : shiftLeft (prependList [0, 1] 0) ∈ Em 1 h := by
        rw [← (hsc.2 1 le_rfl).1]; exact ((hsc.2 1 le_rfl).2.1).mpr rfl
      have heo1 : prependList [0, 1] 0 ∈ Eo 1 h := by
        rw [← hit1]; exact iterate_lub_eo_mem hg hh (tailTuple_mem_eo hv_e) 1
      have hit2_ev : evalSeq G ((lub (Eo 1 h))^[2] (tailTuple (ofList [1, 0]))) =
          h * G 0 + G 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', hit1,
          evalSeq_lub_eo_of_em hg hh hrec heo1 hEm1]
        have hev01 : evalSeq G (prependList [0, 1] 0) = G 1 := by
          rw [evalSeq_prependList _ [0, 1], evalSeq_eq_sum_range (ord_ofList_le [0, 1])]
          simp [Finset.sum_range_succ, hG1]
        rw [hev01, hG1]
      have hmono : ∀ q : ℕ, evalSeq G ((lub (Eo 1 h))^[2] (tailTuple (ofList [1, 0]))) ≤
          evalSeq G ((lub (Eo 1 h))^[q + 2] (tailTuple (ofList [1, 0]))) := by
        intro q
        induction q with
        | zero => exact le_rfl
        | succ q ih =>
          have heo_q := iterate_lub_eo_mem hg hh (tailTuple_mem_eo hv_e) (q + 2)
          have hlt_q := lt_lub_eo hg hh ((lub (Eo 1 h))^[q + 2] (tailTuple (ofList [1, 0])))
          have hev_lt := (toColex_lt_iff_evalSeq_lt_on_eo hg hh hpos hrec heo_q
            (lub_eo_mem hg hh _)).mp hlt_q
          conv_rhs => rw [show q + 1 + 2 = (q + 2) + 1 from by omega, Function.iterate_succ_apply']
          exact ih.trans hev_lt.le
      have hmono_n : h * G 0 + G 1 ≤ evalSeq G (tailTuple δ) := by
        have h := hmono (n - 2)
        rwa [show n - 2 + 2 = n from by omega, hn_eq, hit2_ev] at h
      have ht_ev0 : evalSeq G (tailTuple (ofList [1, 0])) = 0 := by
        have h0 : tailTuple (ofList [1, 0]) = 0 := by
          ext k; rcases k with _ | _ | k <;> simp [tailTuple_def]
        simp [h0]
      rw [hwt, ht_ev0, Nat.sub_zero] at hw_eval
      have h2G0 : 2 * G 0 ≤ h * G 0 := Nat.mul_le_mul_right (G 0) hh2
      omega
    · have h0lt : δ 0 < (ofList [a, b, 1]) 0 := by
        by_contra hge
        rw [show (ofList [a, b, 1]) 0 - δ 0 = 0 by omega, zero_mul, hwt] at hd_eq_w; omega
      obtain ⟨rfl, hδ0⟩ : a = 1 ∧ δ 0 = 0 := by simp at h0lt; omega
      have hn_G0 : G 0 = n := by simpa [hδ0, hwt] using hd_eq_w
      have hlc := longChain_iterate_eq hg hh (zero_mem_ep hg hh)
      have ht : tailTuple (ofList [1, b, 1]) = prependList [0, b, 1] 0 := by
        ext k; rcases k with _ | _ | _ | k <;> simp [tailTuple_def]
      have hb_it : (lub (Eo 1 h))^[b] (prependList [0, 0, 1] 0) = tailTuple (ofList [1, b, 1]) := by
        rw [ht]; exact hlc.2.1 b hb_lt
      have hbn_le : b + n ≤ h + 1 := by
        by_contra hgt
        let m := h + 1 - b
        have hm1_le : m + 1 ≤ n := by omega
        have hit_m : (lub (Eo 1 h))^[m] (tailTuple (ofList [1, b, 1])) =
            (lub (Eo 1 h))^[h + 1] (prependList [0, 0, 1] 0) := by
          rw [← hb_it, ← Function.iterate_add_apply, show m + b = h + 1 by omega]
        have hEm_m : shiftLeft ((lub (Eo 1 h))^[h + 1] (prependList [0, 0, 1] 0)) ∈ Em 1 h :=
          ((hlc.2.2.2 (h + 1) le_rfl).1).mpr rfl
        have heo_h1 : (lub (Eo 1 h))^[h + 1] (prependList [0, 0, 1] 0) ∈ Eo 1 h :=
          iterate_lub_eo_mem hg hh hlc.1 (h + 1)
        have hev_h1 := evalSeq_iterate_lub_eo hg hh hrec hlc.1 (h + 1)
        rw [pathWeight_eq, (hlc.2.2.2 (h + 1) le_rfl).2.1, (hlc.2.2.2 (h + 1) le_rfl).2.2,
          hG1] at hev_h1
        have hev_b := evalSeq_iterate_lub_eo hg hh hrec hlc.1 b
        rw [pathWeight_eq, (hlc.2.2.2 b (by omega)).2.1, (hlc.2.2.2 b (by omega)).2.2,
          hG1, hb_it] at hev_b
        simp only [mul_one, mul_zero] at hev_b
        have hev_m1 : evalSeq G ((lub (Eo 1 h))^[m + 1] (tailTuple (ofList [1, b, 1]))) =
            h * G 0 + (evalSeq G (prependList [0, 0, 1] 0) + (h + 1)) := by
          rw [Function.iterate_succ_apply', hit_m, evalSeq_lub_eo_of_em hg hh hrec heo_h1 hEm_m,
            hev_h1]; ring
        have hmono : ∀ q : ℕ,
            evalSeq G ((lub (Eo 1 h))^[m + 1] (tailTuple (ofList [1, b, 1]))) ≤
              evalSeq G ((lub (Eo 1 h))^[q + (m + 1)] (tailTuple (ofList [1, b, 1]))) := by
          intro q
          induction q with
          | zero => simp
          | succ q ih =>
            have heo_q := iterate_lub_eo_mem hg hh (tailTuple_mem_eo hv_e) (q + (m + 1))
            have hlt_q := lt_lub_eo hg hh
              ((lub (Eo 1 h))^[q + (m + 1)] (tailTuple (ofList [1, b, 1])))
            have hev_lt := (toColex_lt_iff_evalSeq_lt_on_eo hg hh hpos hrec heo_q
              (lub_eo_mem hg hh _)).mp hlt_q
            exact ih.trans (by
              rw [show q + 1 + (m + 1) = (q + (m + 1)) + 1 from by omega,
                Function.iterate_succ_apply']
              exact hev_lt.le)
        have hmono_n : h * G 0 + (evalSeq G (prependList [0, 0, 1] 0) + (h + 1)) ≤
            evalSeq G (tailTuple δ) := by
          have h := hmono (n - (m + 1))
          rwa [show n - (m + 1) + (m + 1) = n from by omega, hn_eq, hev_m1] at h
        rw [hwt] at hw_eval
        have h2G0 : 2 * G 0 ≤ h * G 0 := Nat.mul_le_mul_right (G 0) hh2
        omega
      exact ⟨b, by omega, rfl⟩
  · rintro ⟨b, hb_lt, rfl⟩
    have hb_h : b < h := by omega
    have hform : IsVChainForm 1 h [1, b, 1] :=
      (isVChainForm_def 1 h [1, b, 1]).mpr (.inr ⟨1, b, le_rfl, hb_h, hg, rfl⟩)
    refine ⟨hform, ?_⟩
    have hlc := longChain_iterate_eq hg hh (zero_mem_ep hg hh)
    have hv_e : ofList [1, b, 1] ∈ E 1 h := by
      simpa using prependList_mem_e_of_isEList (isVChainForm_props hform).1 (zero_mem_ep hg hh)
    have ht : tailTuple (ofList [1, b, 1]) = prependList [0, b, 1] 0 := by
      ext k; rcases k with _ | _ | _ | k <;> simp [tailTuple_def]
    let n := G 0
    let δ := (lub (Eo 1 h))^[n] (tailTuple (ofList [1, b, 1]))
    have hδ_eo : δ ∈ Eo 1 h := iterate_lub_eo_mem hg hh (tailTuple_mem_eo hv_e) n
    have hδ_e : δ ∈ E 1 h := (mem_eo_iff.mp hδ_eo).1
    have hb_it : (lub (Eo 1 h))^[b] (prependList [0, 0, 1] 0) = tailTuple (ofList [1, b, 1]) := by
      rw [ht]; exact hlc.2.1 b hb_h
    have hδ_bn : δ = (lub (Eo 1 h))^[b + n] (prependList [0, 0, 1] 0) := by
      dsimp [δ]; rw [Nat.add_comm b n, Function.iterate_add_apply, hb_it]
    have hcolex : toColex (ofList [1, b, 1]) < toColex δ := by
      simpa [δ] using toColex_lt_single_zero_add_iterate_lub_eo hg hh hv_e (by omega : 1 ≤ n) 0
    have hev_b := evalSeq_iterate_lub_eo hg hh hrec hlc.1 b
    have hev_bn := evalSeq_iterate_lub_eo hg hh hrec hlc.1 (b + n)
    have hb_le : b ≤ h + 1 := by omega
    have hbn_le : b + n ≤ h + 1 := by dsimp [n]; omega
    rw [pathWeight_eq, (hlc.2.2.2 b hb_le).2.1, (hlc.2.2.2 b hb_le).2.2, hG1] at hev_b
    rw [pathWeight_eq, (hlc.2.2.2 (b + n) hbn_le).2.1, (hlc.2.2.2 (b + n) hbn_le).2.2,
      hG1] at hev_bn
    have hev_v : evalSeq G (ofList [1, b, 1]) = G 0 + evalSeq G (tailTuple (ofList [1, b, 1])) := by
      conv_lhs => rw [← headTuple_add_tailTuple (ofList [1, b, 1]), headTuple_def]
      simp [evalSeq_add, evalSeq_single]
    refine (hasCollision_def 1 h G (ofList [1, b, 1])).mpr ⟨δ, hδ_e, hcolex, ?_⟩
    rw [hb_it] at hev_b
    rw [hδ_bn]
    dsimp [n] at hev_bn ⊢
    omega

/-- Complete classification for `(g, h) = (1, 2)` (`thm:main-2` Part (2) and `exm:(1,2)`):
`G ∈ HClass 1 2` has the unique expansion property iff `(G 0, G 1) ∉ {(2, 1), (3, 1)}`;
`p = 5 / 6` at `(2, 1)`, `p = 11 / 16` at `(3, 1)`, and `p = r` otherwise. -/
theorem main_theorem_2_part2 {G : ℕ → ℕ} (hG : InHClass 1 2 G) :
    let p := pConst 1 2 G (vCountByLen 1 2 G)
    (HasUniqueExpansion 1 2 G ↔ (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1)) ∧
      ((G 0, G 1) = (2, 1) → vPrefixFinset 1 2 G = {[1, 0, 1], [1, 1, 1]} ∧ p = 5 / 6) ∧
      ((G 0, G 1) = (3, 1) → vPrefixFinset 1 2 G = {[1, 0, 1]} ∧ p = 11 / 16) ∧
      ((G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) → p = rConst 1 2 G) := by
  dsimp only
  have hg : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hh : 0 < (2 : ℕ) := Nat.zero_lt_two
  have hh2 : 2 ≤ (2 : ℕ) := le_rfl
  obtain ⟨hpos, _, _, _⟩ := inHClass_def.mp hG
  have hα : charRootAlpha 1 2 = 2 := by simpa using charRootAlpha_sub_one hh2
  have hω : omegaConst 1 2 = 1 / 2 := by rw [omegaConst_def, hα]
  have hiff : HasUniqueExpansion 1 2 G ↔ (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) := by
    constructor
    · intro huniq
      rw [← vPrefixFinset_eq_empty_iff hg hh hG] at huniq
      refine ⟨fun h21 ↦ ?_, fun h31 ↦ ?_⟩
      · injection h21 with h0 h1
        have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
        rw [huniq, h0] at hv; simp at hv
      · injection h31 with h0 h1
        have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
        rw [huniq, h0] at hv; simp at hv
    · rintro ⟨hne21, hne31⟩
      refine (vPrefixFinset_one_h hh2 hG).1 ?_
      by_cases h1 : G 1 = 1
      · refine .inr ?_
        have h0_pos := hpos 0
        have : G 0 ≠ 2 := fun h0 ↦ hne21 (Prod.ext h0 h1)
        have : G 0 ≠ 3 := fun h0 ↦ hne31 (Prod.ext h0 h1)
        omega
      · exact .inl h1
  refine ⟨hiff, fun h21 ↦ ?_, fun h31 ↦ ?_, fun hnot ↦
    (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp (hiff.mpr hnot)⟩
  · injection h21 with h0 h1
    have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
    have hset : vPrefixFinset 1 2 G = {[1, 0, 1], [1, 1, 1]} := by rw [hv, h0]; decide
    refine ⟨hset, ?_⟩
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, hset, vConst_def, rConst_def, h0, h1, hα, hω]
    simp; norm_num
  · injection h31 with h0 h1
    have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
    have hset : vPrefixFinset 1 2 G = {[1, 0, 1]} := by rw [hv, h0]; decide
    refine ⟨hset, ?_⟩
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, hset, vConst_def, rConst_def, h0, h1, hα, hω]
    simp; norm_num

/-- Complete classification for `(g, h) = (1, 3)` (`thm:main-2` Part (3) and `sec:exm-III`):
`G ∈ HClass 1 3` has the unique expansion property iff `(G 0, G 1) ∉ {(2, 1), (3, 1), (4, 1)}`;
`p = (9 + 2 ω) / 13` at `(2, 1)`, `p = (41 + 25 ω) / 87` at `(3, 1)`,
`p = (55 + 50 ω) / 153` at `(4, 1)`, and `p = r` otherwise. -/
theorem main_theorem_2_part3 {G : ℕ → ℕ} (hG : InHClass 1 3 G) :
    let p := pConst 1 3 G (vCountByLen 1 3 G)
    let ω := omegaConst 1 3
    (HasUniqueExpansion 1 3 G ↔
      (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) ∧ (G 0, G 1) ≠ (4, 1)) ∧
    ((G 0, G 1) = (2, 1) →
      vPrefixFinset 1 3 G = {[1, 0, 1], [1, 1, 1], [1, 2, 1]} ∧ p = (9 + 2 * ω) / 13) ∧
    ((G 0, G 1) = (3, 1) →
      vPrefixFinset 1 3 G = {[1, 0, 1], [1, 1, 1]} ∧ p = (41 + 25 * ω) / 87) ∧
    ((G 0, G 1) = (4, 1) →
      vPrefixFinset 1 3 G = {[1, 0, 1]} ∧ p = (55 + 50 * ω) / 153) ∧
    ((G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) ∧ (G 0, G 1) ≠ (4, 1) → p = rConst 1 3 G) := by
  dsimp only
  have hg : 0 < (1 : ℕ) := Nat.zero_lt_one
  have hh : 0 < (3 : ℕ) := by omega
  have hh2 : 2 ≤ (3 : ℕ) := by omega
  obtain ⟨hpos, _, _, _⟩ := inHClass_def.mp hG
  have hω_pos : 0 < omegaConst 1 3 := omegaConst_pos hh
  have hquad : 1 = omegaConst 1 3 + 3 * omegaConst 1 3 ^ 2 := by
    simpa using omegaConst_nat_pow_rec (g := 1) hh 0
  have hiff : HasUniqueExpansion 1 3 G ↔
      (G 0, G 1) ≠ (2, 1) ∧ (G 0, G 1) ≠ (3, 1) ∧ (G 0, G 1) ≠ (4, 1) := by
    constructor
    · intro huniq
      rw [← vPrefixFinset_eq_empty_iff hg hh hG] at huniq
      refine ⟨fun h21 ↦ ?_, fun h31 ↦ ?_, fun h41 ↦ ?_⟩
      · injection h21 with h0 h1
        have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
        rw [huniq, h0] at hv; simp at hv
      · injection h31 with h0 h1
        have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
        rw [huniq, h0] at hv; simp at hv
      · injection h41 with h0 h1
        have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
        rw [huniq, h0] at hv; simp at hv
    · rintro ⟨hne21, hne31, hne41⟩
      refine (vPrefixFinset_one_h hh2 hG).1 ?_
      by_cases h1 : G 1 = 1
      · refine .inr ?_
        have h0_pos := hpos 0
        have : G 0 ≠ 2 := fun h0 ↦ hne21 (Prod.ext h0 h1)
        have : G 0 ≠ 3 := fun h0 ↦ hne31 (Prod.ext h0 h1)
        have : G 0 ≠ 4 := fun h0 ↦ hne41 (Prod.ext h0 h1)
        omega
      · exact .inl h1
  have h1ω : 1 + omegaConst 1 3 ≠ 0 := by linarith
  refine ⟨hiff, fun h21 ↦ ?_, fun h31 ↦ ?_, fun h41 ↦ ?_, fun hnot ↦
    (uniqueExpansion_iff_vCountByLen_eq_zero hg hh hG).2.mp (hiff.mpr hnot)⟩
  · injection h21 with h0 h1
    have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
    have hset : vPrefixFinset 1 3 G = {[1, 0, 1], [1, 1, 1], [1, 2, 1]} := by
      rw [hv, h0]; decide
    refine ⟨hset, ?_⟩
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, hset,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [vConst_def, rConst_eq_omega hh, h0, h1, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    have hden : (1 : ℝ) + 3 * 2 * omegaConst 1 3 ≠ 0 := by positivity
    field_simp
    linear_combination (39 * omegaConst 1 3 ^ 2 + 17 * omegaConst 1 3 + 17) * hquad
  · injection h31 with h0 h1
    have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
    have hset : vPrefixFinset 1 3 G = {[1, 0, 1], [1, 1, 1]} := by rw [hv, h0]; decide
    refine ⟨hset, ?_⟩
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, hset,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [vConst_def, rConst_eq_omega hh, h0, h1, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    have hden : (1 : ℝ) + 3 * 3 * omegaConst 1 3 ≠ 0 := by positivity
    field_simp
    linear_combination (174 * omegaConst 1 3 ^ 2 + 133 * omegaConst 1 3 + 133) * hquad
  · injection h41 with h0 h1
    have hv := (vPrefixFinset_one_h hh2 hG).2 h1 (by omega)
    have hset : vPrefixFinset 1 3 G = {[1, 0, 1]} := by rw [hv, h0]; decide
    refine ⟨hset, ?_⟩
    rw [pConst_vCountByLen_eq_sub_sum hg hh G, hset, Finset.sum_singleton]
    simp only [vConst_def, rConst_eq_omega hh, h0, h1, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one]
    have hden : (1 : ℝ) + 3 * 4 * omegaConst 1 3 ≠ 0 := by positivity
    field_simp
    linear_combination (153 * omegaConst 1 3 ^ 2 + 251 * omegaConst 1 3 + 251) * hquad

end Papers.arxiv_2609_06795
