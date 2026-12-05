module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Tran, Zixiang Xu,
   "Beating the Ahlswede--Khachatrian bound for the Erdős--Frankl--Pach problem",
   arXiv:2606.23469, https://arxiv.org/abs/2606.23469. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2606_23469.Construction

/-!
# Main Lower Bounds, Mubayi--Zhao Disproof, and 4-Uniform Construction (`arXiv:2606.23469`)

This module completes the formalization of Tran and Xu (*Beating the Ahlswede--Khachatrian
bound for the Erdős--Frankl--Pach problem*, `arXiv:2606.23469`), establishing:

1. **Appendix A and Theorem 1.2(i)**: the `4`-uniform
   construction `ℱ₃` on `Fin n` (`6 ≤ n`), its exact cardinality `(n - 1).choose 3 + n - 3`, its
   VC-dimension bound `VC(ℱ₃) ≤ 3`, and the resulting bound `M_3(n) ≥ (n - 1).choose 3 + n - 3`.
2. **Theorem 1.2(ii)**: the recursive lower bound
   `M_d(n) ≥ (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) + 2 M_{d-4}(n-6)`
   for all `d ≥ 4` and `n ≥ 2 * d`.
3. **Strict beating of `AK_d(n)`, disproof of the Mubayi--Zhao conjecture, and `d = 6` seed**:
   strict improvement `AK_d(n) < M_d(n)` for every `d ≥ 3` and `n ≥ 2 * d`, refutation of
   `Finset.MubayiZhaoConjecture`, and the `d = 6, n ≥ 13` seed lower bound using `d = 2`.
4. **Conjecture 3.1, `[n] = {1, ..., n}` equivalence, and witnesses**:
   asymptotic characterization of `Finset.ErdosFranklPachThreeUniformConjecture`, correspondence
   with 1-based set families on `Finset.Icc 1 n`, and concrete non-degenerate witnesses at
   `(n, d) = (6, 3), (8, 3), (8, 4), (13, 6)`.

## Main declarations

* `Papers.arxiv_2606_23469.threeUniformFamily`,
  `Papers.arxiv_2606_23469.sized_threeUniformFamily`,
  `Papers.arxiv_2606_23469.card_threeUniformFamily`,
  `Papers.arxiv_2606_23469.vcDim_threeUniformFamily_le`.
* `Papers.arxiv_2606_23469.choose_pred_add_sub_le_efpExtremal_three`,
  `Papers.arxiv_2606_23469.recursive_lower_bound_efpExtremal`,
  `Papers.arxiv_2606_23469.main_theorem`.
* `Papers.arxiv_2606_23469.ahlswedeKhachatrianBound_add_choose_le_efpExtremal`,
  `Papers.arxiv_2606_23469.ahlswedeKhachatrianBound_lt_efpExtremal`,
  `Papers.arxiv_2606_23469.not_mubayiZhaoConjectureAt`,
  `Papers.arxiv_2606_23469.not_exists_large_eq_ahlswedeKhachatrianBound`,
  `Papers.arxiv_2606_23469.not_mubayiZhaoConjecture`,
  `Papers.arxiv_2606_23469.efpExtremal_six_seed_bound`.
* `Papers.arxiv_2606_23469.erdosFranklPachThreeUniformConjecture_iff_le`,
  `Papers.arxiv_2606_23469.efpExtremalOn_icc_eq`,
  `Papers.arxiv_2606_23469.main_theorem_icc`,
  `Papers.arxiv_2606_23469.intended_domain_witnesses`.

## Source correspondence

From `improved_lower_bounds_frankl_pach.tex`:

* **Theorem 1.2**: `Papers.arxiv_2606_23469.main_theorem`,
  `Papers.arxiv_2606_23469.choose_pred_add_sub_le_efpExtremal_three`,
  `Papers.arxiv_2606_23469.recursive_lower_bound_efpExtremal`,
  `Papers.arxiv_2606_23469.main_theorem_icc`.
* **Section 1 consequences & `d = 6` remark**:
  `Papers.arxiv_2606_23469.ahlswedeKhachatrianBound_add_choose_le_efpExtremal`,
  `Papers.arxiv_2606_23469.ahlswedeKhachatrianBound_lt_efpExtremal`,
  `Papers.arxiv_2606_23469.not_mubayiZhaoConjecture`,
  `Papers.arxiv_2606_23469.efpExtremal_six_seed_bound`.
* **Section 3 & Conjecture 3.1**:
  `Finset.ErdosFranklPachThreeUniformConjecture`,
  `Papers.arxiv_2606_23469.erdosFranklPachThreeUniformConjecture_iff_le`.
* **Appendix A**:
  `Papers.arxiv_2606_23469.threeUniformFamily`,
  `Papers.arxiv_2606_23469.sized_threeUniformFamily`,
  `Papers.arxiv_2606_23469.card_threeUniformFamily`,
  `Papers.arxiv_2606_23469.vcDim_threeUniformFamily_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2606_23469

/-! ### Appendix A: The 4-uniform construction `ℱ₃` and Theorem 1.2(i) -/

section FourUniformConstruction

/-- The `4`-uniform family `ℱ₃ = {P ∪ A : P ∈ ℬ, |P| ≤ 4, A ∈ binom(U, 4 - |P|)}` on `Fin n`
(`6 ≤ n`) from Appendix A. -/
def threeUniformFamily {n : ℕ} (hn : 6 ≤ n) : Finset (Finset (Fin n)) :=
  corePartFamily hn 3

/-- Definitional unfolding of `threeUniformFamily`. -/
theorem threeUniformFamily_def {n : ℕ} (hn : 6 ≤ n) :
    threeUniformFamily hn = corePartFamily hn 3 :=
  rfl

/-- Membership characterization for `threeUniformFamily`. -/
@[simp]
theorem mem_threeUniformFamily_iff {n : ℕ} (hn : 6 ≤ n) (F : Finset (Fin n)) :
    F ∈ threeUniformFamily hn ↔
      ∃ P ∈ coreB, #P ≤ 4 ∧
        ∃ A : Finset (Fin (n - 6)), #A = 4 - #P ∧ liftPair hn P A = F :=
  mem_corePartFamily_iff hn 3 F

/-- For every `n ≥ 6`, `threeUniformFamily hn` is `4`-uniform. -/
theorem sized_threeUniformFamily {n : ℕ} (hn : 6 ≤ n) :
    (threeUniformFamily hn : Set (Finset (Fin n))).Sized 4 :=
  sized_corePartFamily hn 3

/-- Exact cardinality `#(threeUniformFamily hn) = (n - 1).choose 3 + n - 3` (`6 ≤ n`). -/
theorem card_threeUniformFamily {n : ℕ} (hn : 6 ≤ n) :
    #(threeUniformFamily hn) = (n - 1).choose 3 + n - 3 :=
  card_corePartFamily_three hn

private lemma mem_trace_threeUniformFamily_iff {n : ℕ} (hn : 6 ≤ n)
    (P T : Finset (Fin 6)) (A Y : Finset (Fin (n - 6))) :
    liftPair hn T Y ∈ (threeUniformFamily hn).trace (liftPair hn P A) ↔
      ∃ Q ∈ coreB, #Q ≤ 4 ∧ Q ∩ P = T ∧
        ∃ A' : Finset (Fin (n - 6)), #A' = 4 - #Q ∧ A' ∩ A = Y := by
  rw [Finset.mem_trace]
  constructor
  · rintro ⟨E, hE, hinter⟩
    rw [mem_threeUniformFamily_iff] at hE
    rcases hE with ⟨Q, hQ, hQ4, A', hA', rfl⟩
    rw [Finset.inter_comm, liftPair_inter_liftPair, liftPair_eq_liftPair_iff] at hinter
    exact ⟨Q, hQ, hQ4, hinter.1, A', hA', hinter.2⟩
  · rintro ⟨Q, hQ, hQ4, hQP, A', hA', hA'A⟩
    refine ⟨liftPair hn Q A', (mem_threeUniformFamily_iff hn _).mpr ⟨Q, hQ, hQ4, A', hA', rfl⟩,
      ?_⟩
    rw [Finset.inter_comm, liftPair_inter_liftPair, hQP, hA'A]

/-- **Appendix A**: for every `n ≥ 6`, `VC(ℱ₃) ≤ 3`. -/
theorem vcDim_threeUniformFamily_le {n : ℕ} (hn : 6 ≤ n) :
    (threeUniformFamily hn).vcDim ≤ 3 := by
  refine missing_trace_vcDim_le (sized_threeUniformFamily hn) fun F hF ↦ ?_
  rw [mem_threeUniformFamily_iff] at hF
  rcases hF with ⟨P, hP, hP4, A, hA, rfl⟩
  by_cases h1 : P = coreP1345
  · subst h1
    have hA0 : A = ∅ := Finset.card_eq_zero.mp (by rw [card_coreP1345] at hA; omega)
    subst hA0
    refine ⟨liftPair hn coreT35 ∅,
      (liftPair_subset_liftPair_iff hn coreT35 coreP1345 ∅ ∅).mpr
        ⟨coreT35_ssubset_coreP1345.subset, Finset.Subset.rfl⟩, ?_⟩
    rw [mem_trace_threeUniformFamily_iff]
    rintro ⟨Q, hQ, _, hQP, _⟩
    exact coreB_inter_coreP1345_ne_coreT35 hQ hQP
  · by_cases h2 : P = coreP3456
    · subst h2
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (by rw [card_coreP3456] at hA; omega)
      subst hA0
      refine ⟨liftPair hn coreT45 ∅,
        (liftPair_subset_liftPair_iff hn coreT45 coreP3456 ∅ ∅).mpr
          ⟨coreT45_ssubset_coreP3456.subset, Finset.Subset.rfl⟩, ?_⟩
      rw [mem_trace_threeUniformFamily_iff]
      rintro ⟨Q, hQ, _, hQP, _⟩
      exact coreB_inter_coreP3456_ne_coreT45 hQ hQP
    · have hsig_sub : coreSigma P ⊆ P := (coreSigma_ssubset hP h1 h2).subset
      refine ⟨liftPair hn (coreSigma P) A,
        (liftPair_subset_liftPair_iff hn (coreSigma P) P A A).mpr
          ⟨hsig_sub, Finset.Subset.rfl⟩, ?_⟩
      rw [mem_trace_threeUniformFamily_iff]
      rintro ⟨Q, hQ, hQ4, hQP, A', hA', hA'A⟩
      have hAA' : A ⊆ A' := hA'A ▸ Finset.inter_subset_left
      have hle : #A ≤ #A' := Finset.card_le_card hAA'
      have hQP_card : #Q ≤ #P := by omega
      exact coreSigma_certificate hP h1 h2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQ)) hQP_card hQP

/-- **Theorem 1.2(i)**: for every `n ≥ 6`,
`(n - 1).choose 3 + n - 3 ≤ Finset.efpExtremal 3 n`. -/
theorem choose_pred_add_sub_le_efpExtremal_three {n : ℕ} (hn : 6 ≤ n) :
    (n - 1).choose 3 + n - 3 ≤ Finset.efpExtremal 3 n := by
  rw [← card_threeUniformFamily hn]
  exact Finset.card_le_efpExtremal (sized_threeUniformFamily hn)
    (vcDim_threeUniformFamily_le hn)

end FourUniformConstruction

/-! ### Theorem 1.2(ii), Strict Improvement over `AK_d(n)`, and Mubayi--Zhao Disproof -/

section MainResults

/-- **Theorem 1.2(ii)**: for every `d ≥ 4` and `n ≥ 2 * d`,
`(n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) +
  2 * Finset.efpExtremal (d - 4) (n - 6) ≤ Finset.efpExtremal d n`. -/
theorem recursive_lower_bound_efpExtremal {d n : ℕ} (hd : 4 ≤ d) (hn : 2 * d ≤ n) :
    (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) +
      2 * Finset.efpExtremal (d - 4) (n - 6) ≤
    Finset.efpExtremal d n := by
  have hn6 : 6 ≤ n := by omega
  obtain ⟨ℋ₁, hℋ₁_sz, hℋ₁_vc, hℋ₁_card⟩ := Finset.exists_eq_efpExtremal (d - 4) (n - 6)
  obtain ⟨ℋ₂, hℋ₂_sz, hℋ₂_vc, hℋ₂_card⟩ := Finset.exists_eq_efpExtremal (d - 4) (n - 6)
  have hds : (d - 4) + 1 = d - 3 := by omega
  rw [hds] at hℋ₁_sz hℋ₂_sz
  have hℱ_sz := sized_generalFamily hn6 hd hℋ₁_sz hℋ₂_sz
  have hℱ_vc := vcDim_generalFamily_le hn6 hd hℋ₁_sz hℋ₂_sz hℋ₁_vc hℋ₂_vc
  have hℱ_card := card_generalFamily hn6 hd ℋ₁ ℋ₂
  rw [hℋ₁_card, hℋ₂_card] at hℱ_card
  have hle := Finset.card_le_efpExtremal hℱ_sz hℱ_vc
  omega

/-- **Theorem 1.2**: combined `4`-uniform and general recursive lower bounds
for the Erdős--Frankl--Pach extremal function. -/
theorem main_theorem :
    (∀ n ≥ 6, (n - 1).choose 3 + n - 3 ≤ Finset.efpExtremal 3 n) ∧
    (∀ d ≥ 4, ∀ n ≥ 2 * d,
      (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) +
        2 * Finset.efpExtremal (d - 4) (n - 6) ≤
      Finset.efpExtremal d n) :=
  ⟨fun _ hn ↦ choose_pred_add_sub_le_efpExtremal_three hn,
    fun _ hd _ hn ↦ recursive_lower_bound_efpExtremal hd hn⟩

/-- For every `d ≥ 3` and `n ≥ 2 * d`, `M_d(n)` exceeds the Ahlswede--Khachatrian bound by at
least `(n - 6).choose (d - 3)`. -/
theorem ahlswedeKhachatrianBound_add_choose_le_efpExtremal {d n : ℕ} (hd : 3 ≤ d)
    (hn : 2 * d ≤ n) :
    Finset.ahlswedeKhachatrianBound d n + (n - 6).choose (d - 3) ≤
      Finset.efpExtremal d n := by
  rcases eq_or_lt_of_le hd with rfl | hd4
  · have h3 := choose_pred_add_sub_le_efpExtremal_three (by omega : 6 ≤ n)
    rw [Finset.ahlswedeKhachatrianBound_def]
    simp only [show 3 - 2 = 1 by decide, show 3 - 3 = 0 by decide, Nat.choose_one_right,
      Nat.choose_zero_right]
    omega
  · have h4 := recursive_lower_bound_efpExtremal (by omega : 4 ≤ d) hn
    rw [Finset.ahlswedeKhachatrianBound_def]
    omega

/-- Strict beating of the Ahlswede--Khachatrian bound: for every `d ≥ 3` and `n ≥ 2 * d`,
`AK_d(n) < M_d(n)`. -/
theorem ahlswedeKhachatrianBound_lt_efpExtremal {d n : ℕ} (hd : 3 ≤ d) (hn : 2 * d ≤ n) :
    Finset.ahlswedeKhachatrianBound d n < Finset.efpExtremal d n := by
  have hpos : 0 < (n - 6).choose (d - 3) := Nat.choose_pos (by omega)
  have hle := ahlswedeKhachatrianBound_add_choose_le_efpExtremal hd hn
  omega

/-- Pointwise refutation of the Mubayi--Zhao bound for every `d ≥ 3` and `n ≥ 2 * d`. -/
theorem not_mubayiZhaoConjectureAt {d n : ℕ} (hd : 3 ≤ d) (hn : 2 * d ≤ n) :
    ¬ Finset.MubayiZhaoConjectureAt d n := by
  rw [Finset.mubayiZhaoConjectureAt_def]
  intro h
  have hlt := ahlswedeKhachatrianBound_lt_efpExtremal hd hn
  have hle := h hn
  omega

/-- For every fixed `d ≥ 3`, `M_d(n)` never stabilizes at `AK_d(n)` for large `n`. -/
theorem not_exists_large_eq_ahlswedeKhachatrianBound {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ N : ℕ, ∀ n ≥ N, Finset.efpExtremal d n = Finset.ahlswedeKhachatrianBound d n := by
  rintro ⟨N, hN⟩
  have hlt := ahlswedeKhachatrianBound_lt_efpExtremal hd (le_max_right N (2 * d))
  have heq := hN (max N (2 * d)) (le_max_left N (2 * d))
  omega

/-- **Disproof of the Mubayi--Zhao conjecture**: `Finset.MubayiZhaoConjecture` is false. -/
theorem not_mubayiZhaoConjecture : ¬ Finset.MubayiZhaoConjecture := by
  rw [Finset.mubayiZhaoConjecture_def]
  intro hMZ
  obtain ⟨N, hN⟩ := hMZ 3 (by omega)
  exact not_exists_large_eq_ahlswedeKhachatrianBound (d := 3) (by omega) ⟨N, hN⟩

/-- **Section 1 `d = 6` seed lower bound**: for every `n ≥ 13`,
`M_6(n) ≥ AK_6(n) + (n - 6).choose 3 + 2 * (n - 7).choose 2 + 2`. -/
theorem efpExtremal_six_seed_bound {n : ℕ} (hn : 13 ≤ n) :
    Finset.ahlswedeKhachatrianBound 6 n + (n - 6).choose 3 + 2 * (n - 7).choose 2 + 2 ≤
      Finset.efpExtremal 6 n := by
  have hrec := recursive_lower_bound_efpExtremal (d := 6) (n := n) (by omega) (by omega)
  have hak2 := Finset.ahlswedeKhachatrianBound_le_efpExtremal (d := 2) (n := n - 6)
    (by omega) (by omega)
  rw [Finset.ahlswedeKhachatrianBound_def] at hak2 ⊢
  rw [show 6 - 2 = 4 by decide] at hrec ⊢
  rw [show 6 - 3 = 3 by decide, show 6 - 4 = 2 by decide] at hrec
  have hsub1 : n - 6 - 1 = n - 7 := by omega
  have hsub4 : n - 6 - 4 = n - 10 := by omega
  rw [hsub1, hsub4, show 2 - 2 = 0 by decide, Nat.choose_zero_right] at hak2
  omega

end MainResults

/-! ### Conjecture 3.1, 1-Based `[n] = {1, ..., n}` Correspondence, and Intended Witnesses -/

section ConjectureIccAndWitnesses

/-- Asymptotic upper-bound equivalence for **Conjecture 3.1**: by Theorem
1.2(i), `Finset.ErdosFranklPachThreeUniformConjecture` holds if and only if
`M_3(n) ≤ (n - 1).choose 3 + n - 3` for all sufficiently large `n`. -/
theorem erdosFranklPachThreeUniformConjecture_iff_le :
    Finset.ErdosFranklPachThreeUniformConjecture ↔
      ∃ N : ℕ, ∀ n ≥ N, Finset.efpExtremal 3 n ≤ (n - 1).choose 3 + n - 3 := by
  rw [Finset.erdosFranklPachThreeUniformConjecture_def]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩
  · rintro ⟨N, hN⟩
    refine ⟨max N 6, fun n hn ↦ le_antisymm (hN n (le_trans (le_max_left N 6) hn)) ?_⟩
    exact choose_pred_add_sub_le_efpExtremal_three (le_trans (le_max_right N 6) hn)

/-- Canonical order-preserving embedding `i ↦ i + 1` from `Fin n` into `ℕ` with range
`Finset.Icc 1 n`. -/
def finToIccEmb (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' _ _ h := Fin.ext (by dsimp at h; omega)

/-- Evaluation of `finToIccEmb`. -/
@[simp]
theorem finToIccEmb_apply (n : ℕ) (i : Fin n) :
    finToIccEmb n i = i.val + 1 :=
  rfl

private lemma map_finToIccEmb_subset_icc {n : ℕ} (G : Finset (Fin n)) :
    G.map (finToIccEmb n) ⊆ Finset.Icc 1 n := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  rw [finToIccEmb_apply]
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Partial inverse sending a subset `F ⊆ Finset.Icc 1 n` to the corresponding subset of `Fin n`. -/
def iccToFin (n : ℕ) (F : Finset ℕ) : Finset (Fin n) :=
  (F.filter (· ∈ Finset.Icc 1 n)).attach.image fun x ↦
    ⟨x.1 - 1, by
      have hx := (Finset.mem_filter.mp x.2).2
      rw [Finset.mem_Icc] at hx
      omega⟩

/-- Round-trip identity `(iccToFin n F).map (finToIccEmb n) = F` when `F ⊆ Finset.Icc 1 n`. -/
theorem map_finToIccEmb_iccToFin {n : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.Icc 1 n) :
    (iccToFin n F).map (finToIccEmb n) = F := by
  ext x
  simp only [Finset.mem_map, iccToFin, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_filter, finToIccEmb_apply]
  constructor
  · rintro ⟨_, ⟨y, ⟨hyF, hyIcc⟩, rfl⟩, rfl⟩
    rw [Finset.mem_Icc] at hyIcc
    have hy1 : y - 1 + 1 = y := by omega
    rwa [hy1]
  · intro hxF
    have hxIcc := hF hxF
    rw [Finset.mem_Icc] at hxIcc
    exact ⟨⟨x - 1, by omega⟩, ⟨x, ⟨hxF, hF hxF⟩, rfl⟩, by dsimp; omega⟩

/-- Left inverse identity `iccToFin n (G.map (finToIccEmb n)) = G`. -/
@[simp]
theorem iccToFin_map_finToIccEmb (n : ℕ) (G : Finset (Fin n)) :
    iccToFin n (G.map (finToIccEmb n)) = G := by
  ext ⟨i, hi⟩
  simp only [iccToFin, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_map, finToIccEmb_apply]
  constructor
  · rintro ⟨y, ⟨⟨j, hjG, rfl⟩, _⟩, hEq⟩
    have hjval : j.val = i := by
      have hv := congrArg Fin.val hEq
      dsimp at hv
      omega
    obtain rfl : j = ⟨i, hi⟩ := Fin.ext hjval
    exact hjG
  · intro hiG
    refine ⟨i + 1, ⟨⟨⟨i, hi⟩, hiG, rfl⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    exact Fin.ext (by simp)

private lemma vcDim_image_finToIccEmb (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (ℱ.image (Finset.map (finToIccEmb n))).vcDim = ℱ.vcDim := by
  let emb := finToIccEmb n
  let ℱ' : Finset (Finset ℕ) := ℱ.image (Finset.map emb)
  have hsh : ∀ S : Finset ℕ,
      ℱ'.Shatters S ↔ S ⊆ Finset.Icc 1 n ∧ ℱ.Shatters (iccToFin n S) := by
    intro S
    refine ⟨fun hS ↦ ?_, fun ⟨hSicc, hS⟩ ↦ ?_⟩
    · have hSicc : S ⊆ Finset.Icc 1 n := by
        obtain ⟨F', hF', hSF'⟩ := hS.exists_superset
        obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hF'
        exact hSF'.trans (map_finToIccEmb_subset_icc F)
      refine ⟨hSicc, fun T hT ↦ ?_⟩
      have hT' : T.map emb ⊆ S := by
        rw [← map_finToIccEmb_iccToFin hSicc]
        exact Finset.map_subset_map.mpr hT
      obtain ⟨F', hF', hSF'⟩ := hS hT'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hF'
      refine ⟨F, hF, ?_⟩
      apply Finset.map_injective emb
      rw [Finset.map_inter, map_finToIccEmb_iccToFin hSicc, hSF']
    · intro T' hT'
      have hT'icc : T' ⊆ Finset.Icc 1 n := hT'.trans hSicc
      have hT : iccToFin n T' ⊆ iccToFin n S := by
        rw [← Finset.map_subset_map (f := emb), map_finToIccEmb_iccToFin hT'icc,
          map_finToIccEmb_iccToFin hSicc]
        exact hT'
      obtain ⟨F, hF, hSF⟩ := hS hT
      refine ⟨F.map emb, Finset.mem_image.mpr ⟨F, hF, rfl⟩, ?_⟩
      have hmap : (iccToFin n S ∩ F).map emb = (iccToFin n T').map emb :=
        congrArg (Finset.map emb) hSF
      rwa [Finset.map_inter, map_finToIccEmb_iccToFin hSicc,
        map_finToIccEmb_iccToFin hT'icc] at hmap
  refine le_antisymm ?_ ?_
  · rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_shatterer, hsh S] at hS
    have hcard : #S = #(iccToFin n S) := by
      conv_lhs => rw [← map_finToIccEmb_iccToFin hS.1]
      exact Finset.card_map emb
    rw [hcard]
    exact hS.2.card_le_vcDim
  · rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_shatterer] at hS
    have hS' : ℱ'.Shatters (S.map emb) := by
      rw [hsh]
      refine ⟨map_finToIccEmb_subset_icc S, ?_⟩
      rwa [iccToFin_map_finToIccEmb]
    simpa [Finset.card_map] using hS'.card_le_vcDim

/-- Every `(d + 1)`-uniform family `ℱ` of subsets of `[n] = Finset.Icc 1 n` with `ℱ.vcDim ≤ d`
satisfies `#ℱ ≤ Finset.efpExtremal d n`. -/
theorem card_le_efpExtremal_of_subset_icc {d n : ℕ} {ℱ : Finset (Finset ℕ)}
    (hsub : ∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) (hℱ : (ℱ : Set (Finset ℕ)).Sized (d + 1))
    (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ Finset.efpExtremal d n := by
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.image (iccToFin n)
  have him : 𝒢.image (Finset.map (finToIccEmb n)) = ℱ := by
    ext F
    simp only [𝒢, Finset.mem_image]
    constructor
    · rintro ⟨G, ⟨F', hF', rfl⟩, rfl⟩
      rwa [map_finToIccEmb_iccToFin (hsub F' hF')]
    · intro hF
      exact ⟨iccToFin n F, ⟨F, hF, rfl⟩, map_finToIccEmb_iccToFin (hsub F hF)⟩
  have hinj : Set.InjOn (iccToFin n) (ℱ : Set (Finset ℕ)) := by
    intro F₁ hF₁ F₂ hF₂ hEq
    have h1 := map_finToIccEmb_iccToFin (hsub F₁ hF₁)
    have h2 := map_finToIccEmb_iccToFin (hsub F₂ hF₂)
    rw [← h1, ← h2, hEq]
  have hcard : #𝒢 = #ℱ := Finset.card_image_of_injOn hinj
  have h𝒢_sz : (𝒢 : Set (Finset (Fin n))).Sized (d + 1) := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hG
    have h1 := map_finToIccEmb_iccToFin (hsub F hF)
    calc
      #(iccToFin n F) = #((iccToFin n F).map (finToIccEmb n)) := (Finset.card_map _).symm
      _ = #F := by rw [h1]
      _ = d + 1 := hℱ hF
  have h𝒢_vc : 𝒢.vcDim ≤ d := by
    rw [← vcDim_image_finToIccEmb n 𝒢, him]
    exact hvc
  rw [← hcard]
  exact Finset.card_le_efpExtremal h𝒢_sz h𝒢_vc

/-- Attainment of `Finset.efpExtremal d n` by a `(d + 1)`-uniform family on
`[n] = Finset.Icc 1 n`. -/
theorem exists_subset_icc_eq_efpExtremal (d n : ℕ) :
    ∃ ℱ : Finset (Finset ℕ),
      (∀ F ∈ ℱ, F ⊆ Finset.Icc 1 n) ∧
      (ℱ : Set (Finset ℕ)).Sized (d + 1) ∧
      ℱ.vcDim ≤ d ∧
      #ℱ = Finset.efpExtremal d n := by
  obtain ⟨𝒢, h𝒢_sz, h𝒢_vc, h𝒢_card⟩ := Finset.exists_eq_efpExtremal d n
  refine ⟨𝒢.image (Finset.map (finToIccEmb n)), ?_, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp hF
    exact map_finToIccEmb_subset_icc G
  · intro F hF
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.card_map, h𝒢_sz hG]
  · rw [vcDim_image_finToIccEmb]
    exact h𝒢_vc
  · rw [Finset.card_image_of_injective _ (Finset.map_injective (finToIccEmb n)), h𝒢_card]

/-- Equivalence of `Finset.efpExtremalOn d (Finset.Icc 1 n)` and `Finset.efpExtremal d n`. -/
theorem efpExtremalOn_icc_eq (d n : ℕ) :
    Finset.efpExtremalOn d (Finset.Icc 1 n) = Finset.efpExtremal d n := by
  refine Finset.efpExtremalOn_eq_of_card_eq ?_
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

/-- **Theorem 1.2** on the 1-based interval `[n] = Finset.Icc 1 n`. -/
theorem main_theorem_icc :
    (∀ n ≥ 6, (n - 1).choose 3 + n - 3 ≤ Finset.efpExtremalOn 3 (Finset.Icc 1 n)) ∧
    (∀ d ≥ 4, ∀ n ≥ 2 * d,
      (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) +
        2 * Finset.efpExtremalOn (d - 4) (Finset.Icc 1 (n - 6)) ≤
      Finset.efpExtremalOn d (Finset.Icc 1 n)) := by
  refine ⟨fun n hn ↦ ?_, fun d hd n hn ↦ ?_⟩
  · rw [efpExtremalOn_icc_eq]
    exact choose_pred_add_sub_le_efpExtremal_three hn
  · rw [efpExtremalOn_icc_eq, efpExtremalOn_icc_eq]
    exact recursive_lower_bound_efpExtremal hd hn

/-- Concrete non-degenerate intended-domain witnesses at `(n, d) = (6, 3), (8, 3), (8, 4), (13, 6)`
verifying joint satisfiability, strict improvement over `AK_d(n)`, and explicit `d = 4`
singleton recursion (`ℋ₁ = {{0}}, ℋ₂ = {{1}}` on `Fin 2`). -/
theorem intended_domain_witnesses :
    Nontrivial (Fin 8) ∧
      #(threeUniformFamily (by omega : 6 ≤ 6)) = 13 ∧
      Finset.ahlswedeKhachatrianBound 3 6 = 12 ∧
      13 ≤ Finset.efpExtremal 3 6 ∧
      #(threeUniformFamily (by omega : 6 ≤ 8)) = 40 ∧
      Finset.ahlswedeKhachatrianBound 3 8 = 39 ∧
      40 ≤ Finset.efpExtremal 3 8 ∧
      (let ℋ₁ : Finset (Finset (Fin 2)) := {{0}}
       let ℋ₂ : Finset (Finset (Fin 2)) := {{1}}
       (generalFamily (by omega : 6 ≤ 8) 4 ℋ₁ ℋ₂ : Set (Finset (Fin 8))).Sized 5 ∧
       (generalFamily (by omega : 6 ≤ 8) 4 ℋ₁ ℋ₂).vcDim ≤ 4 ∧
       #(generalFamily (by omega : 6 ≤ 8) 4 ℋ₁ ℋ₂) = 45 ∧
       Finset.ahlswedeKhachatrianBound 4 8 = 41 ∧
       45 ≤ Finset.efpExtremal 4 8) ∧
      1117 ≤ Finset.efpExtremal 6 13 := by
  have h63 : #(threeUniformFamily (by omega : 6 ≤ 6)) = 13 := by
    rw [card_threeUniformFamily]
    decide
  have hak63 : Finset.ahlswedeKhachatrianBound 3 6 = 12 := by
    rw [Finset.ahlswedeKhachatrianBound_def]
    decide
  have h83 : #(threeUniformFamily (by omega : 6 ≤ 8)) = 40 := by
    rw [card_threeUniformFamily]
    decide
  have hak83 : Finset.ahlswedeKhachatrianBound 3 8 = 39 := by
    rw [Finset.ahlswedeKhachatrianBound_def]
    decide
  let ℋ₁ : Finset (Finset (Fin 2)) := {{0}}
  let ℋ₂ : Finset (Finset (Fin 2)) := {{1}}
  have hℋ₁_sz : (ℋ₁ : Set (Finset (Fin 2))).Sized 1 := by
    change ∀ H ∈ ℋ₁, #H = 1
    decide
  have hℋ₂_sz : (ℋ₂ : Set (Finset (Fin 2))).Sized 1 := by
    change ∀ H ∈ ℋ₂, #H = 1
    decide
  have hℋ₁_vc : ℋ₁.vcDim ≤ 0 := by decide
  have hℋ₂_vc : ℋ₂.vcDim ≤ 0 := by decide
  have h84_sz := sized_generalFamily (by omega : 6 ≤ 8) (by omega : 4 ≤ 4) hℋ₁_sz hℋ₂_sz
  have h84_vc := vcDim_generalFamily_le (by omega : 6 ≤ 8) (by omega : 4 ≤ 4)
    hℋ₁_sz hℋ₂_sz hℋ₁_vc hℋ₂_vc
  have h84_card : #(generalFamily (by omega : 6 ≤ 8) 4 ℋ₁ ℋ₂) = 45 := by
    rw [card_generalFamily (by omega : 6 ≤ 8) (by omega : 4 ≤ 4) ℋ₁ ℋ₂]
    have hc1 : #ℋ₁ = 1 := by decide
    have hc2 : #ℋ₂ = 1 := by decide
    rw [hc1, hc2]
    decide
  have hak84 : Finset.ahlswedeKhachatrianBound 4 8 = 41 := by
    rw [Finset.ahlswedeKhachatrianBound_def]
    decide
  have h13_6 : 1117 ≤ Finset.efpExtremal 6 13 := by
    have hseed := efpExtremal_six_seed_bound (by omega : 13 ≤ 13)
    have hval : Finset.ahlswedeKhachatrianBound 6 13 + (13 - 6).choose 3 +
        2 * (13 - 7).choose 2 + 2 = 1117 := by
      rw [Finset.ahlswedeKhachatrianBound_def]
      decide
    omega
  refine ⟨inferInstance, h63, hak63,
    h63 ▸ Finset.card_le_efpExtremal (sized_threeUniformFamily (by omega))
      (vcDim_threeUniformFamily_le (by omega)),
    h83, hak83,
    h83 ▸ Finset.card_le_efpExtremal (sized_threeUniformFamily (by omega))
      (vcDim_threeUniformFamily_le (by omega)),
    ⟨h84_sz, h84_vc, h84_card, hak84, h84_card ▸ Finset.card_le_efpExtremal h84_sz h84_vc⟩,
    h13_6⟩

end ConjectureIccAndWitnesses

end Papers.arxiv_2606_23469
