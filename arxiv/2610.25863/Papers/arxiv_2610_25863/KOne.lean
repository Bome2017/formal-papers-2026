module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Togni, "On Multi-label radio
   Labelings of Graphs", arXiv:2610.25863v2, https://arxiv.org/abs/2610.25863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FoldColoring
public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# `(m, 1)`-Radio Labelings of Graphs (Section 3)

Formalization of Section 3 of Olivier Togni, *On Multi-label radio Labelings of Graphs*
(`arXiv:2610.25863v2`), on canonical `SimpleGraph` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_25863.foldChromaticNumber_sub_one_le_multiRadioNumber_one`,
  `Papers.arxiv_2610_25863.multiRadioNumber_one_le_mul_chromaticNumber_sub_one`, and
  `Papers.arxiv_2610_25863.multiRadioNumber_one_sandwich`: sandwich inequalities comparing
  `m * χ_f(G) - 1`, `χ_m(G) - 1`, `λ_1^m(G)`, and `m * χ(G) - 1` for graphs `G ≠ ⊥` with at least
  one edge, paired with `edgeless_multiRadioNumber_one_gt_mul_chromatic`.
* `Papers.arxiv_2610_25863.petersen_fold_coloring_uses_all_two_subsets`,
  `Papers.arxiv_2610_25863.petersen_multiRadioNumber_two_one`, and
  `Papers.arxiv_2610_25863.petersen_strict_gap`: every `2`-fold `5`-coloring of the Petersen
  graph `KG(5, 2)` uses all ten `2`-subsets of `Fin 5`, yielding `λ_1^2(KG(5, 2)) = 5 > 4 =
  χ_2(KG(5, 2)) - 1`.
* `Papers.arxiv_2610_25863.bipartite_multiRadioNumber_one` and
  `Papers.arxiv_2610_25863.bot_fin_two_bipartite_multiRadioNumber_one_ne`: exact evaluation
  `λ_1^m(B) = 2 * m - 1` for bipartite graphs `B ≠ ⊥` with `1 ≤ m`, plus the edgeless bipartite
  counterexample on `Fin 2`.
* `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_one`,
  `Papers.arxiv_2610_25863.cycleGraph_multiRadioNumber_one_ceil`,
  `Papers.arxiv_2610_25863.tableT1m1_cycleGraph_eleven_three`, and
  `Papers.arxiv_2610_25863.tableT1m1_cycleGraph_seven_six`: exact `(m, 1)`-radio number of
  `cycleGraph n` (`n ≥ 2`, `m ≥ 1`) in both natural-division and real-ceiling forms, together with
  verification of the `C_{11}` (`m = 3`) and `C_7` (`m = 6`) examples.

## Source correspondence

* `mlcol2.tex` (`arXiv:2610.25863v2`), Section 3
  (`mlcol2.tex:188-366`):
  - Proposition `\label{p1}` (`mlcol2.tex:191-193`, proof `196-204`):
    `foldChromaticNumber_sub_one_le_multiRadioNumber_one`,
    `multiRadioNumber_one_le_mul_chromaticNumber_sub_one`, `multiRadioNumber_one_sandwich`.
  - Petersen-graph remark (`mlcol2.tex:207-209`): `petersen_fold_coloring_uses_all_two_subsets`,
    `petersen_multiRadioNumber_two_one`, `petersen_strict_gap`.
  - Corollary `\label{c1}` (`mlcol2.tex:211-213`): `bipartite_multiRadioNumber_one`,
    `bot_fin_two_bipartite_multiRadioNumber_one_ne`.
  - Proposition `\label{l1mcycle}` (`mlcol2.tex:219-224`, proof `227-317`):
    `cycleGraph_multiRadioNumber_one`, `cycleGraph_multiRadioNumber_one_ceil`.
  - Figure `\label{t1m1}` (`mlcol2.tex:319-366`): `cycleElevenThreeTable`,
    `tableT1m1_cycleGraph_eleven_three`, `cycleSevenSixTable`, `tableT1m1_cycleGraph_seven_six`.
-/

public section

namespace Papers.arxiv_2610_25863

open SimpleGraph

/-! ### 1. General `(m, 1)`-Radio Bounds -/

section GeneralOneBounds

private lemma isMultiRadioLabeling_one_of_isFinsetSeparated {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {ℓ : V → Finset ℕ} (hcard : ∀ v : V, (ℓ v).card = m)
    (hsep : ∀ v : V, Nat.IsFinsetSeparated 2 (ℓ v))
    (hdisj : ∀ ⦃u v : V⦄, G.Adj u v → Disjoint (ℓ u) (ℓ v)) :
    G.IsMultiRadioLabeling m 1 ℓ := by
  refine isMultiRadioLabeling_iff.mpr ⟨hcard, fun x y cx hx cy hy hne ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hcxcy : cx ≠ cy := fun h ↦ hne (congrArg (x, ·) h)
    have hs := Nat.isIntSeparated_iff.mp (Nat.isFinsetSeparated_iff.mp (hsep x) cx hx cy hy hcxcy)
    rw [G.edist_self, zero_add]
    exact Nat.cast_le.mpr hs
  · by_cases hadj : G.Adj x y
    · rw [edist_eq_one_iff_adj.mpr hadj]
      have hne_c : cx ≠ cy := fun h ↦ Finset.disjoint_left.mp (hdisj hadj) hx (h ▸ hy)
      have h1 : 1 ≤ Int.natAbs ((cx : ℤ) - cy) := by omega
      exact_mod_cast Nat.add_le_add_left h1 1
    · have hpos : 0 < G.edist x y := edist_pos_of_ne hxy
      have hne1 : G.edist x y ≠ 1 := fun h ↦ hadj (edist_eq_one_iff_adj.mp h)
      have h2 : (2 : ℕ∞) ≤ G.edist x y :=
        Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) hne1.symm)
      exact h2.trans le_self_add

/-- For every finite simple graph `G` and `m : ℕ`, `χ_m(G) - 1 ≤ λ_1^m(G)`. -/
theorem foldChromaticNumber_sub_one_le_multiRadioNumber_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (m : ℕ) :
    G.foldChromaticNumber m - 1 ≤ G.multiRadioNumber m 1 := by
  obtain ⟨ℓ, hℓ, hle⟩ := G.exists_optimal_isMultiRadioLabeling m 1
  let s := G.multiRadioNumber m 1
  have hcol : G.IsFoldColorable m (s + 1) := by
    let φ : V → Finset (Fin (s + 1)) := fun v ↦
      (ℓ v).attach.map ⟨fun c ↦ ⟨c.1, Nat.lt_succ_of_le (hle v c.1 c.2)⟩,
        fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
    refine (isFoldColorable_def G m (s + 1)).mpr
      ⟨φ, isFoldColoring_iff.mpr ⟨fun v ↦ ?_, fun u v hadj ↦ ?_⟩⟩
    · simp [φ, hℓ.card_eq v]
    · have hpair : Nat.IsFinsetPairSeparated 1 (ℓ u) (ℓ v) := by
        simpa using hℓ.isFinsetPairSeparated_of_edist_le (d := 1) hadj.ne
          (edist_eq_one_iff_adj.mpr hadj).le
      have hdisj := Nat.disjoint_of_isFinsetPairSeparated le_rfl hpair
      refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp hxu
      obtain ⟨⟨b, hb⟩, _, hxb⟩ := Finset.mem_map.mp hxv
      have hab : a = b := by
        have h' := congrArg Fin.val hxb
        change b = a at h'
        exact h'.symm
      exact Finset.disjoint_left.mp hdisj ha (hab ▸ hb)
  have hfc : G.foldChromaticNumber m ≤ s + 1 := foldChromaticNumber_le_iff.mpr hcol
  omega

/-- For every finite simple graph `G ≠ ⊥` with at least one edge and every `m : ℕ`,
`λ_1^m(G) ≤ m * χ(G) - 1`. -/
theorem multiRadioNumber_one_le_mul_chromaticNumber_sub_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) (m : ℕ) :
    G.multiRadioNumber m 1 ≤ m * G.chromaticNumber.toNat - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [multiRadioNumber_zero_left]
  · obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    set q := G.chromaticNumber.toNat
    have h2_le : (2 : ℕ∞) ≤ G.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hG
    have hne_top : G.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
    have hq2 : 2 ≤ q := by
      have : ((2 : ℕ) : ℕ∞) ≤ (q : ℕ∞) := by simpa [q, ENat.natCast_toNat hne_top] using h2_le
      exact Nat.cast_le.mp this
    let emb (v : V) : ℕ ↪ ℕ :=
      ⟨fun i ↦ i * q + (C v).val, fun i₁ i₂ h ↦
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (Nat.add_right_cancel h)⟩
    let ℓ : V → Finset ℕ := fun v ↦ (Finset.range m).map (emb v)
    refine multiRadioNumber_le_iff.mpr
      ⟨ℓ, isMultiRadioLabeling_one_of_isFinsetSeparated ?_ ?_ ?_, ?_⟩
    · intro v; simp [ℓ]
    · intro v
      rw [Nat.isFinsetSeparated_iff]
      intro a ha b hb hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
      have hij : i ≠ j := fun h ↦ hab (by subst h; rfl)
      rw [Nat.isIntSeparated_iff]
      change 2 ≤ Int.natAbs (((i * q + (C v).val : ℕ) : ℤ) - ((j * q + (C v).val : ℕ) : ℤ))
      have hfac : (((i * q + (C v).val : ℕ) : ℤ) - ((j * q + (C v).val : ℕ) : ℤ)) =
          ((i : ℤ) - j) * (q : ℤ) := by push_cast; ring
      rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
      have hpos : 1 ≤ Int.natAbs ((i : ℤ) - j) := by omega
      calc
        2 ≤ q := hq2
        _ = 1 * q := (one_mul q).symm
        _ ≤ Int.natAbs ((i : ℤ) - j) * q := Nat.mul_le_mul_right q hpos
    · intro u v hadj
      refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hxu
      obtain ⟨j, _, hx⟩ := Finset.mem_map.mp hxv
      have hmod := congrArg (· % q) hx
      change (j * q + (C v).val) % q = (i * q + (C u).val) % q at hmod
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (C v).isLt,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (C u).isLt] at hmod
      exact C.valid hadj (Fin.ext hmod.symm)
    · intro v c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
      rw [Finset.mem_range] at hi
      have hcv : (C v).val ≤ q - 1 := Nat.le_sub_one_of_lt (C v).isLt
      have hmul : i * q ≤ (m - 1) * q := Nat.mul_le_mul_right q (Nat.le_sub_one_of_lt hi)
      have hmq : (m - 1) * q + (q - 1) = m * q - 1 := by
        cases m with
        | zero => omega
        | succ m' => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      change i * q + (C v).val ≤ m * q - 1
      omega

/-- For any finite simple graph `G ≠ ⊥` and `1 ≤ m`,
`m * χ_f(G) - 1 ≤ χ_m(G) - 1 ≤ λ_1^m(G) ≤ m * χ(G) - 1`. -/
theorem multiRadioNumber_one_sandwich {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * G.fractionalChromaticNumber - 1 ≤ (G.foldChromaticNumber m : ℝ) - 1 ∧
      (G.foldChromaticNumber m : ℝ) - 1 ≤ (G.multiRadioNumber m 1 : ℝ) ∧
      (G.multiRadioNumber m 1 : ℝ) ≤ (m : ℝ) * (G.chromaticNumber.toNat : ℝ) - 1 := by
  have hfrac : (m : ℝ) * G.fractionalChromaticNumber ≤ (G.foldChromaticNumber m : ℝ) :=
    G.mul_fractionalChromaticNumber_le_foldChromaticNumber hm
  have hfc_nat : G.foldChromaticNumber m ≤ G.multiRadioNumber m 1 + 1 := by
    have h := foldChromaticNumber_sub_one_le_multiRadioNumber_one G m
    omega
  have hfc_real : (G.foldChromaticNumber m : ℝ) - 1 ≤ (G.multiRadioNumber m 1 : ℝ) := by
    have : (G.foldChromaticNumber m : ℝ) ≤ (G.multiRadioNumber m 1 : ℝ) + 1 := by
      exact_mod_cast hfc_nat
    linarith
  have hchr_nat : G.multiRadioNumber m 1 ≤ m * G.chromaticNumber.toNat - 1 :=
    multiRadioNumber_one_le_mul_chromaticNumber_sub_one hG m
  have h2_le : (2 : ℕ∞) ≤ G.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hG
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨_, G.colorable_of_fintype⟩
  have hq2 : 2 ≤ G.chromaticNumber.toNat := by
    have : ((2 : ℕ) : ℕ∞) ≤ (G.chromaticNumber.toNat : ℕ∞) := by
      simpa [ENat.natCast_toNat hne_top] using h2_le
    exact Nat.cast_le.mp this
  have hprod12 : 1 * 2 ≤ m * G.chromaticNumber.toNat := Nat.mul_le_mul hm hq2
  have hprod : 1 ≤ m * G.chromaticNumber.toNat := by omega
  have hchr_real :
      (G.multiRadioNumber m 1 : ℝ) ≤ (m : ℝ) * (G.chromaticNumber.toNat : ℝ) - 1 := by
    have h1 : (G.multiRadioNumber m 1 : ℝ) ≤ ((m * G.chromaticNumber.toNat - 1 : ℕ) : ℝ) := by
      exact_mod_cast hchr_nat
    rwa [Nat.cast_sub hprod, Nat.cast_mul, Nat.cast_one] at h1
  exact ⟨by linarith, hfc_real, hchr_real⟩

/-- Sharpness witness for the `G ≠ ⊥` hypothesis: on the edgeless graph on `Fin 2`,
`λ_1^2(⊥) = 2 > 1 = 2 * χ(⊥) - 1`. -/
theorem edgeless_multiRadioNumber_one_gt_mul_chromatic :
    (⊥ : SimpleGraph (Fin 2)).multiRadioNumber 2 1 = 2 ∧
      2 * (⊥ : SimpleGraph (Fin 2)).chromaticNumber.toNat - 1 = 1 := by
  refine ⟨?_, ?_⟩
  · simpa using multiRadioNumber_bot (V := Fin 2) (m := 2) (k := 1) (by omega)
  · simp [chromaticNumber_bot]

end GeneralOneBounds

/-! ### 2. Petersen Graph Separation Remark -/

section PetersenRemark

private lemma not_disjoint_of_mem_indep
    {I : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hI : (kneserGraph (Fin 5) 2).IsIndepSet (I : Set {s : Finset (Fin 5) // s.card = 2}))
    {s t : {s : Finset (Fin 5) // s.card = 2}} (hs : s ∈ I) (ht : t ∈ I) :
    ¬ Disjoint s.1 t.1 := by
  intro hd
  by_cases hst : s = t
  · subst hst; have hc := s.2; rw [Disjoint.eq_bot_of_self hd] at hc; simp at hc
  · exact hI hs ht hst ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hd)

private lemma eq_pair_of_subset {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {x y : α} (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) : s = {x, y} := by
  refine (Finset.eq_of_subset_of_card_le (s := {x, y}) (t := s) (fun z hz ↦ ?_)
    (by rw [hs, Finset.card_pair hxy])).symm
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact hx
  · rw [Finset.mem_singleton.mp hz']; exact hy

private lemma petersen_indepSet_card_four_is_star
    {I : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hI : (kneserGraph (Fin 5) 2).IsIndepSet (I : Set {s : Finset (Fin 5) // s.card = 2}))
    (hcard : I.card = 4) :
    ∃ x : Fin 5, ∀ s ∈ I, x ∈ s.1 := by
  by_contra hno
  push Not at hno
  obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  obtain ⟨a, b, hab, hs₁_eq⟩ := Finset.card_eq_two.mp s₁.2
  obtain ⟨s₂, hs₂, ha_s₂⟩ := hno a
  have hb_s₂ : b ∈ s₂.1 := by
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₁ hs₂)
    rw [hs₁_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁
    exact hx₁.elim (fun h ↦ False.elim (ha_s₂ (h ▸ hx₂))) (fun h ↦ h ▸ hx₂)
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hb_s₂, s₂.2] : (s₂.1.erase b).card = 1)
  have hc_er : c ∈ s₂.1.erase b := hc_eq ▸ Finset.mem_singleton_self c
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
  have hc_mem : c ∈ s₂.1 := (Finset.mem_erase.mp hc_er).2
  have hca : c ≠ a := fun h ↦ ha_s₂ (h ▸ hc_mem)
  have hs₂_eq : s₂.1 = {b, c} := eq_pair_of_subset s₂.2 hcb.symm hb_s₂ hc_mem
  obtain ⟨s₃, hs₃, hb_s₃⟩ := hno b
  have ha_s₃ : a ∈ s₃.1 := by
    obtain ⟨x, hx₁, hx₃⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₁ hs₃)
    rw [hs₁_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁
    exact hx₁.elim (fun h ↦ h ▸ hx₃) (fun h ↦ False.elim (hb_s₃ (h ▸ hx₃)))
  have hc_s₃ : c ∈ s₃.1 := by
    obtain ⟨x, hx₂, hx₃⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₂ hs₃)
    rw [hs₂_eq, Finset.mem_insert, Finset.mem_singleton] at hx₂
    exact hx₂.elim (fun h ↦ False.elim (hb_s₃ (h ▸ hx₃))) (fun h ↦ h ▸ hx₃)
  have hs₃_eq : s₃.1 = {a, c} := eq_pair_of_subset s₃.2 hca.symm ha_s₃ hc_s₃
  have hsub : I.image Subtype.val ⊆ ({ {a, b}, {b, c}, {a, c} } : Finset (Finset (Fin 5))) := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    by_cases has : a ∈ s.1
    · by_cases hbs : b ∈ s.1
      · simp [eq_pair_of_subset s.2 hab has hbs]
      · obtain ⟨x, hx₂, hxs⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₂ hs)
        rw [hs₂_eq, Finset.mem_insert, Finset.mem_singleton] at hx₂
        have hcs : c ∈ s.1 := hx₂.elim (fun h ↦ False.elim (hbs (h ▸ hxs))) (fun h ↦ h ▸ hxs)
        simp [eq_pair_of_subset s.2 hca.symm has hcs]
    · obtain ⟨x, hx₁, hxs₁⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₁ hs)
      rw [hs₁_eq, Finset.mem_insert, Finset.mem_singleton] at hx₁
      have hbs : b ∈ s.1 := hx₁.elim (fun h ↦ False.elim (has (h ▸ hxs₁))) (fun h ↦ h ▸ hxs₁)
      obtain ⟨y, hx₃, hxs₃⟩ := Finset.not_disjoint_iff.mp (not_disjoint_of_mem_indep hI hs₃ hs)
      rw [hs₃_eq, Finset.mem_insert, Finset.mem_singleton] at hx₃
      have hcs : c ∈ s.1 := hx₃.elim (fun h ↦ False.elim (has (h ▸ hxs₃))) (fun h ↦ h ▸ hxs₃)
      simp [eq_pair_of_subset s.2 hcb.symm hbs hcs]
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective I Subtype.val_injective, hcard] at hcard_le
  have h3 : ({ {a, b}, {b, c}, {a, c} } : Finset (Finset (Fin 5))).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_singleton _).le)))
  omega

private lemma petersen_star_card_le_four (x : Fin 5) :
    (Finset.univ.filter fun s : {s : Finset (Fin 5) // s.card = 2} ↦ x ∈ s.1).card ≤ 4 := by
  let S := Finset.univ.filter fun s : {s : Finset (Fin 5) // s.card = 2} ↦ x ∈ s.1
  have hsub : S.image Subtype.val ⊆ (Finset.univ.erase x).image (fun y ↦ {x, y}) := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hA
    have hx : x ∈ s.1 := (Finset.mem_filter.mp hs).2
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hx, s.2] : (s.1.erase x).card = 1)
    have hy_er : y ∈ s.1.erase x := hy ▸ Finset.mem_singleton_self y
    have hy_ne : y ≠ x := (Finset.mem_erase.mp hy_er).1
    refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_univ y⟩, ?_⟩
    exact (eq_pair_of_subset s.2 hy_ne.symm hx (Finset.mem_erase.mp hy_er).2).symm
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S Subtype.val_injective] at hle
  exact hle.trans (Finset.card_image_le.trans (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]))

/-- Every `2`-fold `5`-coloring of the Petersen graph `KG(5, 2)` uses every `2`-subset of `Fin 5`
on at least one vertex. -/
theorem petersen_fold_coloring_uses_all_two_subsets
    {φ : {s : Finset (Fin 5) // s.card = 2} → Finset (Fin 5)}
    (hφ : (kneserGraph (Fin 5) 2).IsFoldColoring 2 5 φ)
    {A : Finset (Fin 5)} (hA : A.card = 2) :
    ∃ v : {s : Finset (Fin 5) // s.card = 2}, φ v = A := by
  let I : Fin 5 → Finset {s : Finset (Fin 5) // s.card = 2} :=
    fun c ↦ Finset.univ.filter fun v ↦ c ∈ φ v
  have hI_indep : ∀ c : Fin 5,
      (kneserGraph (Fin 5) 2).IsIndepSet (I c : Set {s : Finset (Fin 5) // s.card = 2}) := by
    intro c u hu v hv _ hadj
    exact Finset.disjoint_left.mp (hφ.disjoint hadj)
      (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  have hI_le : ∀ c : Fin 5, (I c).card ≤ 4 := fun c ↦
    (hI_indep c).card_le_indepNum.trans_eq indepNum_kneserGraph_fin_five_two
  have hcardV : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
    rw [card_finset_card_eq, Fintype.card_fin]; decide
  have hsum_eq : ∑ c : Fin 5, (I c).card = 20 := by
    have h1 : ∀ c : Fin 5, (I c).card =
        ∑ v : {s : Finset (Fin 5) // s.card = 2}, if c ∈ φ v then 1 else 0 := fun c ↦ by
      rw [Finset.card_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 : ∀ v : {s : Finset (Fin 5) // s.card = 2},
        (∑ c : Fin 5, if c ∈ φ v then 1 else 0) = 2 := fun v ↦ by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hφ.card_eq v]
    simp [h2, hcardV]
  have hI_eq : ∀ c : Fin 5, (I c).card = 4 := fun c ↦ by
    by_contra hne
    have hlt : (I c).card < 4 := lt_of_le_of_ne (hI_le c) hne
    have hsplit :=
      (Finset.add_sum_erase Finset.univ (fun d ↦ (I d).card) (Finset.mem_univ c)).symm
    have hrest : ∑ d ∈ Finset.univ.erase c, (I d).card ≤ ∑ _d ∈ Finset.univ.erase c, 4 :=
      Finset.sum_le_sum fun d _ ↦ hI_le d
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c),
      Finset.card_fin, smul_eq_mul] at hrest
    omega
  have hstar_ex : ∀ c : Fin 5, ∃ x : Fin 5,
      I c = Finset.univ.filter fun s : {s : Finset (Fin 5) // s.card = 2} ↦ x ∈ s.1 := fun c ↦ by
    obtain ⟨x, hx⟩ := petersen_indepSet_card_four_is_star (hI_indep c) (hI_eq c)
    refine ⟨x, Finset.eq_of_subset_of_card_le (fun s hs ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, hx s hs⟩) (by rw [hI_eq c]; exact petersen_star_card_le_four x)⟩
  choose x hx using hstar_ex
  have hx_inj : Function.Injective x := by
    intro c₁ c₂ heq
    by_contra hne
    have hex_pair : ∀ z : Fin 5, ∃ s t : {s : Finset (Fin 5) // s.card = 2},
        Disjoint s.1 t.1 ∧ z ∉ s.1 ∧ z ∉ t.1 := fun z ↦ by
      fin_cases z
      · exact ⟨⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩, by decide, by decide, by decide⟩
      · exact ⟨⟨{0, 2}, by decide⟩, ⟨{3, 4}, by decide⟩, by decide, by decide, by decide⟩
      · exact ⟨⟨{0, 1}, by decide⟩, ⟨{3, 4}, by decide⟩, by decide, by decide, by decide⟩
      · exact ⟨⟨{0, 1}, by decide⟩, ⟨{2, 4}, by decide⟩, by decide, by decide, by decide⟩
      · exact ⟨⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, by decide, by decide, by decide⟩
    obtain ⟨s, t, hdisj_st, hzs, hzt⟩ := hex_pair (x c₁)
    have hdisj_φ := hφ.disjoint ((kneserGraph_adj_iff_disjoint (by omega) s t).mpr hdisj_st)
    have hnot : ∀ c, x c = x c₁ → c ∉ φ s ∪ φ t := fun c hxc hmem ↦ by
      rcases Finset.mem_union.mp hmem with hs | ht
      · have hm : s ∈ I c := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
        rw [hx c, hxc] at hm; exact hzs (Finset.mem_filter.mp hm).2
      · have hm : t ∈ I c := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
        rw [hx c, hxc] at hm; exact hzt (Finset.mem_filter.mp hm).2
    have hsub : φ s ∪ φ t ⊆ (Finset.univ.erase c₁).erase c₂ := fun c hc ↦
      Finset.mem_erase.mpr ⟨fun hc₂ ↦ hnot c₂ heq.symm (hc₂ ▸ hc),
        Finset.mem_erase.mpr ⟨fun hc₁ ↦ hnot c₁ rfl (hc₁ ▸ hc), Finset.mem_univ c⟩⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_φ, hφ.card_eq s, hφ.card_eq t,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ c₂⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c₁), Finset.card_fin] at hcard_le
    omega
  let v : {s : Finset (Fin 5) // s.card = 2} :=
    ⟨A.image x, by rw [Finset.card_image_of_injective A hx_inj, hA]⟩
  refine ⟨v, Finset.ext fun c ↦ ?_⟩
  have hv_mem : c ∈ φ v ↔ v ∈ I c := by simp [I]
  rw [hv_mem, hx c, Finset.mem_filter, and_iff_right (Finset.mem_univ v)]
  simp only [v, Finset.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hx_inj hax ▸ ha, fun hc ↦ ⟨c, hc, rfl⟩⟩

private lemma petersen_ne_bot : kneserGraph (Fin 5) 2 ≠ ⊥ := by
  refine ne_bot_iff_exists_adj.mpr ⟨⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ?_⟩
  exact (kneserGraph_adj_iff_disjoint (by omega) _ _).mpr (by decide)

private lemma petersen_chromaticNumber_eq_three :
    (kneserGraph (Fin 5) 2).chromaticNumber = 3 := by
  have hle : (kneserGraph (Fin 5) 2).chromaticNumber ≤ 3 := by
    let col : {s : Finset (Fin 5) // s.card = 2} → Fin 3 := fun s ↦
      if (0 : Fin 5) ∈ s.1 then 0 else if (1 : Fin 5) ∈ s.1 then 1 else 2
    refine Colorable.chromaticNumber_le ⟨Coloring.mk col fun {u v} hadj heq ↦ ?_⟩
    have hdisj : Disjoint u.1 v.1 := (kneserGraph_adj_iff_disjoint (by omega) u v).mp hadj
    by_cases hu0 : (0 : Fin 5) ∈ u.1 <;> by_cases hv0 : (0 : Fin 5) ∈ v.1
    · exact Finset.disjoint_left.mp hdisj hu0 hv0
    · by_cases hv1 : (1 : Fin 5) ∈ v.1 <;> simp [col, hu0, hv0, hv1] at heq
    · by_cases hu1 : (1 : Fin 5) ∈ u.1 <;> simp [col, hu0, hv0, hu1] at heq
    · by_cases hu1 : (1 : Fin 5) ∈ u.1 <;> by_cases hv1 : (1 : Fin 5) ∈ v.1
      · exact Finset.disjoint_left.mp hdisj hu1 hv1
      · simp [col, hu0, hv0, hu1, hv1] at heq
      · simp [col, hu0, hv0, hu1, hv1] at heq
      · have hsub : u.1 ∪ v.1 ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun a ha ↦ by
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
          rcases Finset.mem_union.mp ha with hau | hav <;>
            (rcases ha' with rfl | rfl | rfl | rfl | rfl <;> simp_all)
        have hcard :=
          (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
        rw [u.2, v.2, show ({2, 3, 4} : Finset (Fin 5)).card = 3 by decide] at hcard
        omega
  have hnot_bip : ¬ (kneserGraph (Fin 5) 2).IsBipartite := by
    rintro ⟨C⟩
    let v₀ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 1}, by decide⟩
    let v₁ : {s : Finset (Fin 5) // s.card = 2} := ⟨{2, 3}, by decide⟩
    let v₂ : {s : Finset (Fin 5) // s.card = 2} := ⟨{0, 4}, by decide⟩
    let v₃ : {s : Finset (Fin 5) // s.card = 2} := ⟨{1, 2}, by decide⟩
    let v₄ : {s : Finset (Fin 5) // s.card = 2} := ⟨{3, 4}, by decide⟩
    have h01 := C.valid ((kneserGraph_adj_iff_disjoint (by omega) v₀ v₁).mpr (by decide))
    have h12 := C.valid ((kneserGraph_adj_iff_disjoint (by omega) v₁ v₂).mpr (by decide))
    have h23 := C.valid ((kneserGraph_adj_iff_disjoint (by omega) v₂ v₃).mpr (by decide))
    have h34 := C.valid ((kneserGraph_adj_iff_disjoint (by omega) v₃ v₄).mpr (by decide))
    have h40 := C.valid ((kneserGraph_adj_iff_disjoint (by omega) v₄ v₀).mpr (by decide))
    have := (C v₀).isLt; have := (C v₁).isLt; have := (C v₂).isLt
    have := (C v₃).isLt; have := (C v₄).isLt
    omega
  have hge : (3 : ℕ∞) ≤ (kneserGraph (Fin 5) 2).chromaticNumber := by
    by_contra hlt
    have hle2 : (kneserGraph (Fin 5) 2).chromaticNumber ≤ 2 := by
      rcases eq_top_or_lt_top (kneserGraph (Fin 5) 2).chromaticNumber with htop | hfin
      · rw [htop] at hlt; exact False.elim (hlt (by decide))
      · lift (kneserGraph (Fin 5) 2).chromaticNumber to ℕ using hfin.ne with k hk
        have hk3 : k < 3 := by exact_mod_cast not_le.mp hlt
        exact_mod_cast (by omega : k ≤ 2)
    exact hnot_bip (chromaticNumber_le_iff_colorable.mp hle2)
  exact le_antisymm hle hge

/-- Petersen graph remark: `λ_1^2(KG(5, 2)) = 5`, strictly exceeding `χ_2(KG(5, 2)) - 1 = 4`,
while `χ_f(KG(5, 2)) = 5 / 2`. -/
theorem petersen_multiRadioNumber_two_one :
    (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 = 5 ∧
      (kneserGraph (Fin 5) 2).foldChromaticNumber 2 - 1 = 4 ∧
      (kneserGraph (Fin 5) 2).fractionalChromaticNumber = 5 / 2 := by
  have hub : (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 ≤ 5 := by
    have h1 := multiRadioNumber_one_le_mul_chromaticNumber_sub_one petersen_ne_bot 2
    rw [petersen_chromaticNumber_eq_three] at h1
    exact h1
  have hlb : 5 ≤ (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 := by
    by_contra hlt
    obtain ⟨ℓ, hℓ, hbound⟩ := multiRadioNumber_le_iff.mp (by omega :
      (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 ≤ 4)
    let φ : {s : Finset (Fin 5) // s.card = 2} → Finset (Fin 5) := fun v ↦
      (ℓ v).attach.map ⟨fun c ↦ ⟨c.1, Nat.lt_succ_of_le (hbound v c.1 c.2)⟩,
        fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)⟩
    have hφ : (kneserGraph (Fin 5) 2).IsFoldColoring 2 5 φ := by
      refine isFoldColoring_iff.mpr ⟨fun v ↦ by simp [φ, hℓ.card_eq v], fun u v hadj ↦ ?_⟩
      have hpair : Nat.IsFinsetPairSeparated 1 (ℓ u) (ℓ v) := by
        simpa using hℓ.isFinsetPairSeparated_of_edist_le (d := 1) hadj.ne
          (edist_eq_one_iff_adj.mpr hadj).le
      have hdisj := Nat.disjoint_of_isFinsetPairSeparated le_rfl hpair
      refine Finset.disjoint_left.mpr fun x hxu hxv ↦ ?_
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp hxu
      obtain ⟨⟨b, hb⟩, _, hxb⟩ := Finset.mem_map.mp hxv
      have hab : a = b := (congrArg Fin.val hxb).symm
      exact Finset.disjoint_left.mp hdisj ha (hab ▸ hb)
    obtain ⟨v, hv⟩ := petersen_fold_coloring_uses_all_two_subsets hφ (A := {0, 1}) (by decide)
    have h0_mem : (0 : Fin 5) ∈ φ v := by rw [hv]; decide
    have h1_mem : (1 : Fin 5) ∈ φ v := by rw [hv]; decide
    obtain ⟨⟨a, ha⟩, _, ha0⟩ := Finset.mem_map.mp h0_mem
    obtain ⟨⟨b, hb⟩, _, hb1⟩ := Finset.mem_map.mp h1_mem
    have ha_val : a = 0 := congrArg Fin.val ha0
    have hb_val : b = 1 := congrArg Fin.val hb1
    subst ha_val; subst hb_val
    have hsep := Nat.isIntSeparated_iff.mp
      (Nat.isFinsetSeparated_iff.mp (hℓ.isFinsetSeparated v) 0 ha 1 hb (by omega))
    omega
  refine ⟨le_antisymm hub hlb, ?_, fractionalChromaticNumber_kneserGraph_fin_five_two⟩
  rw [foldChromaticNumber_kneserGraph_fin_five_two_two]

/-- Strict gap on the Petersen graph: `χ_2(KG(5, 2)) - 1 < λ_1^2(KG(5, 2))` and
`⌈2 * χ_f(KG(5, 2))⌉ - 1 < λ_1^2(KG(5, 2))`. -/
theorem petersen_strict_gap :
    (kneserGraph (Fin 5) 2).foldChromaticNumber 2 - 1 <
        (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 ∧
      Nat.ceil ((2 : ℝ) * (kneserGraph (Fin 5) 2).fractionalChromaticNumber) - 1 <
        (kneserGraph (Fin 5) 2).multiRadioNumber 2 1 := by
  obtain ⟨h1, h2, h3⟩ := petersen_multiRadioNumber_two_one
  refine ⟨by omega, ?_⟩
  rw [h1, h3, show (2 : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  omega

end PetersenRemark

/-! ### 3. Bipartite Graphs -/

section BipartiteGraphs

/-- Exact `(m, 1)`-radio number of any bipartite graph `B ≠ ⊥` with at least one edge and
`1 ≤ m`: `λ_1^m(B) = 2 * m - 1`. -/
theorem bipartite_multiRadioNumber_one {V : Type*} [Fintype V] {B : SimpleGraph V}
    (hbip : B.IsBipartite) (hne : B ≠ ⊥) {m : ℕ} (hm : 1 ≤ m) :
    B.multiRadioNumber m 1 = 2 * m - 1 := by
  have hsand := multiRadioNumber_one_sandwich hne hm
  have hfrac : B.fractionalChromaticNumber = 2 :=
    fractionalChromaticNumber_eq_two_of_isBipartite hbip hne
  have hchr : B.chromaticNumber = 2 := chromaticNumber_eq_two_iff.mpr ⟨hbip, hne⟩
  have htoNat : B.chromaticNumber.toNat = 2 := by rw [hchr]; rfl
  rw [hfrac, htoNat] at hsand
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = (m : ℝ) * 2 - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul]
    norm_num; ring
  have hle : (2 * m - 1 : ℕ) ≤ B.multiRadioNumber m 1 := by
    exact_mod_cast (hcast ▸ hsand.1.trans hsand.2.1 :
      ((2 * m - 1 : ℕ) : ℝ) ≤ (B.multiRadioNumber m 1 : ℝ))
  have hge : B.multiRadioNumber m 1 ≤ 2 * m - 1 := by
    have h := multiRadioNumber_one_le_mul_chromaticNumber_sub_one hne m
    rw [htoNat, mul_comm] at h
    exact h
  exact le_antisymm hge hle

/-- Sharpness witness: `⊥ : SimpleGraph (Fin 2)` is bipartite, yet `λ_1^2(⊥) = 2 ≠ 3 = 2 * 2 - 1`,
showing that `B ≠ ⊥` is required in the bipartite `(m, 1)`-radio number formula. -/
theorem bot_fin_two_bipartite_multiRadioNumber_one_ne :
    (⊥ : SimpleGraph (Fin 2)).IsBipartite ∧
      (⊥ : SimpleGraph (Fin 2)).multiRadioNumber 2 1 ≠ 2 * 2 - 1 := by
  refine ⟨IsBipartite.bot (Fin 2), ?_⟩
  rw [edgeless_multiRadioNumber_one_gt_mul_chromatic.1]
  decide

end BipartiteGraphs

/-! ### 4. Cycle Graphs and Explicit Tables -/

section CycleGraphs

private lemma cycleGraph_ne_bot {n : ℕ} (hn : 2 ≤ n) : cycleGraph n ≠ ⊥ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ne_bot_iff_exists_adj.mpr ⟨0, 1, cycleGraph_adj.mpr (Or.inr (sub_zero 1))⟩

private lemma cycleGraph_isBipartite_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (cycleGraph n).IsBipartite := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
  have hdvd : 2 ∣ k + 2 := even_iff_two_dvd.mp heven
  have hstep : ∀ a b : Fin (k + 2), b - a = 1 → a.val % 2 ≠ b.val % 2 := fun a b hab ↦ by
    have hb : b = a + 1 := by rw [← hab]; abel
    have h1 : (1 : Fin (k + 2)).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
    have hmod : (a.val + 1) % (k + 2) % 2 = (a.val + 1) % 2 :=
      Nat.mod_mod_of_dvd (a.val + 1) hdvd
    rw [hb, Fin.val_add, h1, hmod]; omega
  intro u v hadj heq
  have hval := congrArg Fin.val heq
  dsimp only at hval
  rcases cycleGraph_adj.mp hadj with huv | hvu
  · exact (hstep v u huv).symm hval
  · exact hstep u v hvu hval

private lemma cycleGraph_odd_adj_iff {p : ℕ} (hp : 1 ≤ p) {u v : Fin (2 * p + 1)} :
    (cycleGraph (2 * p + 1)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  have h1 : (1 : Fin (2 * p + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)
  rw [cycleGraph_adj']
  simp only [Fin.ext_iff, h1]

private def cycleCase1Label (m p : ℕ) (v : Fin (2 * p + 1)) : Finset ℕ :=
  if v.val ≤ 2 * m then
    (Finset.range m).image (fun j ↦ (2 * j + 1 + v.val) % (2 * m + 1))
  else if v.val % 2 = 1 then
    (Finset.range m).image (fun j ↦ 2 * j + 1)
  else
    (Finset.range m).image (fun j ↦ 2 * j)

private lemma cycleCase1_shift_sep {m i : ℕ} (hi : i ≤ 2 * m) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < m) (hj₂ : j₂ < m) (hne : j₁ ≠ j₂) :
    Nat.IsIntSeparated 2 ((2 * j₁ + 1 + i) % (2 * m + 1))
      ((2 * j₂ + 1 + i) % (2 * m + 1)) := by
  have mod_val : ∀ j < m,
      ((2 * j + 1 + i) % (2 * m + 1) = 2 * j + 1 + i) ∨
        ((2 * j + 1 + i) % (2 * m + 1) + (2 * m + 1) = 2 * j + 1 + i) := by
    intro j hj
    by_cases h : 2 * j + 1 + i < 2 * m + 1
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [Nat.isIntSeparated_iff]
  rcases mod_val j₁ hj₁ with h₁ | h₁ <;> rcases mod_val j₂ hj₂ with h₂ | h₂
  all_goals omega

private lemma cycleCase1_shift_disjoint {m i : ℕ} (hi : i < 2 * m) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < m) (hj₂ : j₂ < m) :
    (2 * j₁ + 1 + i) % (2 * m + 1) ≠ (2 * j₂ + 1 + (i + 1)) % (2 * m + 1) := by
  have mod_val₁ : ((2 * j₁ + 1 + i) % (2 * m + 1) = 2 * j₁ + 1 + i) ∨
      ((2 * j₁ + 1 + i) % (2 * m + 1) + (2 * m + 1) = 2 * j₁ + 1 + i) := by
    by_cases h : 2 * j₁ + 1 + i < 2 * m + 1
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have mod_val₂ : ((2 * j₂ + 1 + (i + 1)) % (2 * m + 1) = 2 * j₂ + 1 + (i + 1)) ∨
      ((2 * j₂ + 1 + (i + 1)) % (2 * m + 1) + (2 * m + 1) = 2 * j₂ + 1 + (i + 1)) := by
    by_cases h : 2 * j₂ + 1 + (i + 1) < 2 * m + 1
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rcases mod_val₁ with h₁ | h₁ <;> rcases mod_val₂ with h₂ | h₂
  all_goals omega

private lemma cycleCase1Label_isMultiRadioLabeling {m p : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p) :
    (cycleGraph (2 * p + 1)).IsMultiRadioLabeling m 1 (cycleCase1Label m p) := by
  refine isMultiRadioLabeling_one_of_isFinsetSeparated ?_ ?_ ?_
  · intro v
    dsimp only [cycleCase1Label]
    split_ifs with h1 h2
    · rw [Finset.card_image_of_injOn ?_, Finset.card_range]
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      by_contra hne
      have hsep := cycleCase1_shift_sep h1 (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne
      rw [heq, Nat.isIntSeparated_self_iff] at hsep
      omega
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
  · intro v
    rw [Nat.isFinsetSeparated_iff]
    intro a ha b hb hab
    dsimp only [cycleCase1Label] at ha hb
    split_ifs at ha hb with h1 h2
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
      exact cycleCase1_shift_sep h1 (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂)
        (fun h ↦ hab (by subst h; rfl))
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
      rw [Nat.isIntSeparated_iff]; omega
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
      rw [Nat.isIntSeparated_iff]; omega
  · have hsucc_disj : ∀ u : Fin (2 * p + 1),
        Disjoint (cycleCase1Label m p u) (cycleCase1Label m p (u + 1)) := by
      intro u
      have h1_val : (1 : Fin (2 * p + 1)).val = 1 :=
        Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)
      have hu_succ : (u + 1).val = (u.val + 1) % (2 * p + 1) := by
        rw [Fin.val_add, h1_val]
      refine Finset.disjoint_left.mpr fun c hcu hcv ↦ ?_
      by_cases hlt : u.val < 2 * m
      · have hle₁ : u.val ≤ 2 * m := hlt.le
        have hval_eq : (u + 1).val = u.val + 1 := by
          rw [hu_succ, Nat.mod_eq_of_lt (by omega)]
        have hle₂ : (u + 1).val ≤ 2 * m := by omega
        dsimp only [cycleCase1Label] at hcu hcv
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle₁))] at hcu
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle₂))] at hcv
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hcu
        obtain ⟨j₂, hj₂, hEq⟩ := Finset.mem_image.mp hcv
        rw [hval_eq] at hEq
        exact cycleCase1_shift_disjoint hlt (Finset.mem_range.mp hj₁)
          (Finset.mem_range.mp hj₂) hEq.symm
      · by_cases heq2m : u.val = 2 * m
        · dsimp only [cycleCase1Label] at hcu
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq2m.le))] at hcu
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hcu
          have hj₁' := Finset.mem_range.mp hj₁
          have hc_even : (2 * j₁ + 1 + u.val) % (2 * m + 1) = 2 * j₁ := by
            rw [heq2m, show 2 * j₁ + 1 + 2 * m = (2 * m + 1) + 2 * j₁ by ring,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hu1_odd : cycleCase1Label m p (u + 1) =
              (Finset.range m).image (fun j ↦ 2 * j + 1) := by
            dsimp only [cycleCase1Label]
            by_cases hmp_eq : m = p
            · have hu1_zero : (u + 1).val = 0 := by
                rw [hu_succ, heq2m, hmp_eq, Nat.mod_self]
              rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), hu1_zero]
              ext x; simp only [Finset.mem_image, Finset.mem_range, add_zero]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact ⟨j, hj, (Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * m + 1)).symm⟩
              · rintro ⟨j, hj, rfl⟩
                exact ⟨j, hj, Nat.mod_eq_of_lt (by omega : 2 * j + 1 < 2 * m + 1)⟩
            · have hu1_val : (u + 1).val = 2 * m + 1 := by
                rw [hu_succ, heq2m, Nat.mod_eq_of_lt (by omega)]
              rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
          rw [hu1_odd] at hcv
          obtain ⟨j₂, _, hc_odd⟩ := Finset.mem_image.mp hcv
          omega
        · have hgt2m : 2 * m < u.val := by omega
          by_cases hu_last : u.val = 2 * p
          · have hu1_zero : (u + 1).val = 0 := by
              rw [hu_succ, hu_last, Nat.mod_self]
            dsimp only [cycleCase1Label] at hcu hcv
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
              ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcu
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), hu1_zero] at hcv
            obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hcu
            obtain ⟨j₂, hj₂, hEq⟩ := Finset.mem_image.mp hcv
            have hj₂' := Finset.mem_range.mp hj₂
            rw [add_zero, Nat.mod_eq_of_lt (by omega)] at hEq
            omega
          · have hu1_val : (u + 1).val = u.val + 1 := by
              rw [hu_succ, Nat.mod_eq_of_lt (by omega)]
            dsimp only [cycleCase1Label] at hcu hcv
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcu
            rw [ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcv
            split_ifs at hcu hcv with hpar₁ hpar₂
            · omega
            · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hcu
              obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hcv
              omega
            · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hcu
              obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hcv
              omega
            · omega
    intro u v hadj
    rcases (cycleGraph_odd_adj_iff (by omega : 1 ≤ p)).mp hadj with huv | hvu
    · have hu : u = v + 1 := by rw [← huv]; abel
      rw [hu]; exact (hsucc_disj v).symm
    · have hv : v = u + 1 := by rw [← hvu]; abel
      rw [hv]; exact hsucc_disj u

private lemma cycleCase1Label_le {m p : ℕ} (hm : 1 ≤ m) (v : Fin (2 * p + 1)) {c : ℕ}
    (hc : c ∈ cycleCase1Label m p v) : c ≤ 2 * m := by
  dsimp only [cycleCase1Label] at hc
  split_ifs at hc
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hj; omega
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
    rw [Finset.mem_range] at hj; omega

private def cycleCase2Val (p i j : ℕ) : ℕ :=
  2 * j + (j + (i * p) % (2 * p + 1)) / p

private def cycleCase2Label (m p : ℕ) (v : Fin (2 * p + 1)) : Finset ℕ :=
  (Finset.range m).image (cycleCase2Val p v.val)

private lemma cycleCase2Val_mono (p i : ℕ) : Monotone (cycleCase2Val p i) := by
  intro j₁ j₂ hj
  have hdiv : (j₁ + (i * p) % (2 * p + 1)) / p ≤ (j₂ + (i * p) % (2 * p + 1)) / p :=
    Nat.div_le_div_right (Nat.add_le_add_right hj _)
  dsimp only [cycleCase2Val]
  omega

private lemma cycleCase2Val_step {p i j₁ j₂ : ℕ} (h : j₁ < j₂) :
    cycleCase2Val p i j₁ + 2 ≤ cycleCase2Val p i j₂ := by
  have h1 : (j₁ + (i * p) % (2 * p + 1)) / p ≤ (j₁ + 1 + (i * p) % (2 * p + 1)) / p :=
    Nat.div_le_div_right (by omega)
  have hsucc : cycleCase2Val p i j₁ + 2 ≤ cycleCase2Val p i (j₁ + 1) := by
    dsimp only [cycleCase2Val]; omega
  exact hsucc.trans (cycleCase2Val_mono p i h)

private lemma cycleCase2Label_isMultiRadioLabeling {m p : ℕ} (hp : 1 ≤ p) :
    (cycleGraph (2 * p + 1)).IsMultiRadioLabeling m 1 (cycleCase2Label m p) := by
  refine isMultiRadioLabeling_one_of_isFinsetSeparated ?_ ?_ ?_
  · intro v
    rw [cycleCase2Label, Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have := cycleCase2Val_step (p := p) (i := v.val) hlt; omega
      · rfl
      · have := cycleCase2Val_step (p := p) (i := v.val) hgt; omega), Finset.card_range]
  · intro v
    rw [Nat.isFinsetSeparated_iff]
    intro a ha b hb hab
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Nat.isIntSeparated_iff]
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := cycleCase2Val_step (p := p) (i := v.val) hlt; omega
    · exact False.elim (hab rfl)
    · have := cycleCase2Val_step (p := p) (i := v.val) hgt; omega
  · have hsucc_disj : ∀ u : Fin (2 * p + 1),
        Disjoint (cycleCase2Label m p u) (cycleCase2Label m p (u + 1)) := by
      intro u
      set t := (u.val * p) % (2 * p + 1)
      set t' := ((u + 1).val * p) % (2 * p + 1)
      have h1_val : (1 : Fin (2 * p + 1)).val = 1 :=
        Nat.mod_eq_of_lt (by omega : 1 < 2 * p + 1)
      have ht' : t' = (t + p) % (2 * p + 1) := by
        dsimp only [t', t]
        rw [Fin.val_add, h1_val, Nat.mod_mul_mod, Nat.add_mul, one_mul, Nat.mod_add_mod]
      have ht_lt : t < 2 * p + 1 := Nat.mod_lt _ (by omega)
      have hstep : ∀ j₁ j₂ : ℕ,
          cycleCase2Val p u.val j₁ ≠ cycleCase2Val p u.val j₂ + 1 := by
        intro j₁ j₂ heq
        rcases le_or_gt j₁ j₂ with hle | hlt
        · have := cycleCase2Val_mono p u.val hle; omega
        · have := cycleCase2Val_step (p := p) (i := u.val) hlt; omega
      refine Finset.disjoint_left.mpr fun c hcu hcv ↦ ?_
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hcu
      obtain ⟨j₂, _, hEq⟩ := Finset.mem_image.mp hcv
      by_cases htp : t ≤ p
      · have ht'_eq : t' = t + p := by rw [ht', Nat.mod_eq_of_lt (by omega)]
        have hval_eq : cycleCase2Val p (u + 1).val j₂ = cycleCase2Val p u.val j₂ + 1 := by
          dsimp only [cycleCase2Val]
          change 2 * j₂ + (j₂ + t') / p = 2 * j₂ + (j₂ + t) / p + 1
          rw [ht'_eq, show j₂ + (t + p) = (j₂ + t) + p by ring,
            Nat.add_div_right _ (by omega)]
          omega
        rw [hval_eq] at hEq
        exact hstep j₁ j₂ hEq.symm
      · have ht'_eq : t' = t - p - 1 := by
          rw [ht', show t + p = (t - p - 1) + (2 * p + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        cases j₂ with
        | zero =>
          have h0_rhs : cycleCase2Val p (u + 1).val 0 = 0 := by
            dsimp only [cycleCase2Val]
            change 2 * 0 + (0 + t') / p = 0
            rw [ht'_eq]
            simp only [mul_zero, zero_add]
            exact Nat.div_eq_of_lt (by omega)
          have h0_lhs : 1 ≤ cycleCase2Val p u.val 0 := by
            dsimp only [cycleCase2Val]
            change 1 ≤ 2 * 0 + (0 + t) / p
            simp only [mul_zero, zero_add]
            exact Nat.div_pos (by omega) (by omega)
          have hle_lhs := cycleCase2Val_mono p u.val (Nat.zero_le j₁)
          rw [h0_rhs] at hEq
          omega
        | succ k =>
          have hval_eq : cycleCase2Val p (u + 1).val (k + 1) = cycleCase2Val p u.val k + 1 := by
            dsimp only [cycleCase2Val]
            change 2 * (k + 1) + (k + 1 + t') / p = 2 * k + (k + t) / p + 1
            have hdiv : (k + 1 + t') / p + 1 = (k + t) / p := by
              rw [ht'_eq, show k + 1 + (t - p - 1) = k + t - p by omega,
                ← Nat.add_div_right _ (by omega), show k + t - p + p = k + t by omega]
            omega
          rw [hval_eq] at hEq
          exact hstep j₁ k hEq.symm
    intro u v hadj
    rcases (cycleGraph_odd_adj_iff hp).mp hadj with huv | hvu
    · have hu : u = v + 1 := by rw [← huv]; abel
      rw [hu]; exact (hsucc_disj v).symm
    · have hv : v = u + 1 := by rw [← hvu]; abel
      rw [hv]; exact hsucc_disj u

private lemma cycleCase2Label_le {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (v : Fin (2 * p + 1)) {c : ℕ} (hc : c ∈ cycleCase2Label m p v) :
    c ≤ 2 * m + (m + p - 1) / p - 1 := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
  rw [Finset.mem_range] at hj
  set t := (v.val * p) % (2 * p + 1)
  have ht : t ≤ 2 * p := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hdiv : (j + t) / p ≤ (m + p - 1) / p + 1 := by
    calc
      (j + t) / p ≤ (m + p - 1 + p) / p := Nat.div_le_div_right (by omega)
      _ = (m + p - 1) / p + 1 := Nat.add_div_right _ (by omega)
  have hpos : 1 ≤ (m + p - 1) / p := Nat.div_pos (by omega) (by omega)
  change 2 * j + (j + t) / p ≤ 2 * m + (m + p - 1) / p - 1
  omega

private lemma nat_ceil_div_eq {a b : ℕ} (hb : 1 ≤ b) :
    Nat.ceil ((a : ℝ) / (b : ℝ)) = (a + b - 1) / b := by
  set q := (a + b - 1) / b
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  refine le_antisymm ?_ ?_
  · refine Nat.ceil_le.mpr ?_
    refine (div_le_iff₀ hb_pos).mpr ?_
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hrem : (a + b - 1) % b ≤ b - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hb)
    have hmul : q * b = b * ((a + b - 1) / b) := mul_comm _ _
    have hnat : a ≤ q * b := by omega
    exact_mod_cast hnat
  · by_cases hq : q = 0
    · rw [hq]; exact Nat.zero_le _
    · refine Nat.le_of_not_lt fun hlt ↦ ?_
      have hceil_le : Nat.ceil ((a : ℝ) / (b : ℝ)) ≤ q - 1 := Nat.le_sub_one_of_lt hlt
      have hdiv_le : (a : ℝ) / (b : ℝ) ≤ ((q - 1 : ℕ) : ℝ) :=
        Nat.le_of_ceil_le hceil_le
      have hnat_le : a ≤ (q - 1) * b := by
        exact_mod_cast (div_le_iff₀ hb_pos).mp hdiv_le
      have hq_mul : q * b ≤ a + b - 1 := Nat.div_mul_le_self (a + b - 1) b
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have ha_eq : a = 0 := by omega
        have hq0 : q = 0 := by
          dsimp only [q]; rw [ha_eq, zero_add]; exact Nat.div_eq_of_lt (by omega)
        exact hq hq0
      have hmul : q * b = (q - 1) * b + b := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq1]
      omega

private lemma odd_cycle_div_eq {p m : ℕ} (hp : 1 ≤ p) :
    (2 * (2 * p + 1) * m + (2 * p + 1 - 2)) / (2 * p + 1 - 1) = 2 * m + (m + p - 1) / p := by
  have hlin : 2 * (2 * p + 1) * m = 2 * m + (2 * p) * (2 * m) := by ring
  have hp2 : 2 * p + 1 - 2 = 2 * p - 1 := by omega
  have hp1 : 2 * p + 1 - 1 = 2 * p := by omega
  rw [hp1, hp2, hlin, show 2 * m + (2 * p) * (2 * m) + (2 * p - 1) =
    (2 * m + 2 * p - 1) + (2 * p) * (2 * m) by omega, Nat.add_mul_div_left _ _ (by omega)]
  have h3 : (2 * m + 2 * p - 1) / (2 * p) = (m + p - 1) / p := by
    by_cases hm : m = 0
    · subst hm
      rw [mul_zero, zero_add, Nat.div_eq_of_lt (by omega : 2 * p - 1 < 2 * p),
        zero_add, Nat.div_eq_of_lt (by omega : p - 1 < p)]
    · set q := (m + p - 1) / p
      set r := (m + p - 1) % p
      have hdm := Nat.div_add_mod (m + p - 1) p
      have hr : r < p := Nat.mod_lt _ hp
      have hsplit : 2 * m + 2 * p - 1 = (2 * r + 1) + (2 * p) * q := by
        have h2 : 2 * m + 2 * p - 1 = 2 * (m + p - 1) + 1 := by omega
        rw [h2, ← hdm]; ring
      rw [hsplit, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega : 2 * r + 1 < 2 * p), zero_add]
  omega

/-- Exact `(m, 1)`-radio number of every cycle graph `C_n` (`n ≥ 2`, `m ≥ 1`):
`λ_1^m(C_n) = ⌈m * χ_f(C_n)⌉ - 1`, which equals `2 * m - 1` for even `n` and
`⌈(2 * n * m) / (n - 1)⌉ - 1` for odd `n`. -/
theorem cycleGraph_multiRadioNumber_one {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (cycleGraph n).multiRadioNumber m 1 =
        Nat.ceil ((m : ℝ) * (cycleGraph n).fractionalChromaticNumber) - 1 ∧
      (cycleGraph n).multiRadioNumber m 1 =
        if Even n then 2 * m - 1 else (2 * n * m + (n - 2)) / (n - 1) - 1 := by
  by_cases heven : Even n
  · have hval := bipartite_multiRadioNumber_one (cycleGraph_isBipartite_of_even hn heven)
      (cycleGraph_ne_bot hn) hm
    have hfrac : (cycleGraph n).fractionalChromaticNumber = 2 := by
      rw [fractionalChromaticNumber_cycleGraph hn, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
    have hceil : Nat.ceil ((m : ℝ) * (cycleGraph n).fractionalChromaticNumber) = 2 * m := by
      rw [hfrac]
      have hmul : (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) := by push_cast; ring
      rw [hmul, Nat.ceil_natCast]
    rw [hceil, ite_eq_left_iff.mpr (fun h ↦ absurd heven h)]
    exact ⟨by omega, hval⟩
  · obtain ⟨p, rfl⟩ := Nat.not_even_iff_odd.mp heven
    have hp : 1 ≤ p := by omega
    have hfrac : (cycleGraph (2 * p + 1)).fractionalChromaticNumber =
        ((2 * p + 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [fractionalChromaticNumber_cycleGraph hn,
        ite_eq_right_iff.mpr (fun h ↦ absurd h heven)]
      have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
      push_cast; field_simp; ring
    have hceil_eq : Nat.ceil ((m : ℝ) * (cycleGraph (2 * p + 1)).fractionalChromaticNumber) =
        2 * m + (m + p - 1) / p := by
      rw [hfrac]
      have hmul : (m : ℝ) * (((2 * p + 1 : ℕ) : ℝ) / (p : ℝ)) =
          ((m * (2 * p + 1) : ℕ) : ℝ) / (p : ℝ) := by
        push_cast; ring
      rw [hmul, nat_ceil_div_eq hp]
      have hlin : m * (2 * p + 1) = m + p * (2 * m) := by ring
      rw [hlin, show m + p * (2 * m) + p - 1 = (m + p - 1) + p * (2 * m) by omega,
        Nat.add_mul_div_left _ _ hp]
      omega
    have hlb : 2 * m + (m + p - 1) / p - 1 ≤ (cycleGraph (2 * p + 1)).multiRadioNumber m 1 := by
      have hsand := multiRadioNumber_one_sandwich (cycleGraph_ne_bot hn) hm
      have hreal : (m : ℝ) * (cycleGraph (2 * p + 1)).fractionalChromaticNumber ≤
          (((cycleGraph (2 * p + 1)).multiRadioNumber m 1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith [hsand.1, hsand.2.1]
      have hceil_le := Nat.ceil_le.mpr hreal
      rw [hceil_eq] at hceil_le
      omega
    have hub : (cycleGraph (2 * p + 1)).multiRadioNumber m 1 ≤
        2 * m + (m + p - 1) / p - 1 := by
      by_cases hmp : m ≤ p
      · have hquot : (m + p - 1) / p = 1 := by
          have h1 : m + p - 1 = (m - 1) + p * 1 := by omega
          rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
        rw [hquot]
        exact multiRadioNumber_le_iff.mpr ⟨cycleCase1Label m p,
          cycleCase1Label_isMultiRadioLabeling hm hmp, fun v c hc ↦ cycleCase1Label_le hm v hc⟩
      · exact multiRadioNumber_le_iff.mpr ⟨cycleCase2Label m p,
          cycleCase2Label_isMultiRadioLabeling hp, fun v c hc ↦ cycleCase2Label_le hm hp v hc⟩
    have heq : (cycleGraph (2 * p + 1)).multiRadioNumber m 1 = 2 * m + (m + p - 1) / p - 1 :=
      le_antisymm hub hlb
    have hdiv_eq : (2 * (2 * p + 1) * m + (2 * p + 1 - 2)) / (2 * p + 1 - 1) =
        2 * m + (m + p - 1) / p := odd_cycle_div_eq hp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heven), hceil_eq, hdiv_eq]
    exact ⟨heq, heq⟩

/-- Real-ceiling formulation of the exact `(m, 1)`-radio number of `cycleGraph n` (`n ≥ 2`,
`m ≥ 1`): `2 * m - 1` when `n` is even, and `⌈(2 * n / (n - 1)) * m⌉ - 1` when `n` is odd. -/
theorem cycleGraph_multiRadioNumber_one_ceil {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (cycleGraph n).multiRadioNumber m 1 =
      if Even n then 2 * m - 1
      else Nat.ceil ((2 * (n : ℝ) / ((n : ℝ) - 1)) * (m : ℝ)) - 1 := by
  obtain ⟨hfrac, hdiv⟩ := cycleGraph_multiRadioNumber_one hn hm
  by_cases heven : Even n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h] at hdiv ⊢
    exact hdiv
  · rw [hfrac, fractionalChromaticNumber_cycleGraph hn,
      ite_eq_right_iff.mpr fun h ↦ absurd h heven,
      ite_eq_right_iff.mpr fun h ↦ absurd h heven, mul_comm]

/-- Explicit `(3, 1)`-radio labeling of `C_{11}` of span `6`. -/
def cycleElevenThreeTable : Fin 11 → Finset ℕ :=
  ![{1, 3, 5}, {2, 4, 6}, {3, 5, 0}, {4, 6, 1}, {5, 0, 2}, {6, 1, 3},
    {0, 2, 4}, {1, 3, 5}, {0, 2, 4}, {1, 3, 5}, {0, 2, 4}]

/-- Definitional unfolding of `cycleElevenThreeTable`. -/
theorem cycleElevenThreeTable_def :
    cycleElevenThreeTable =
      ![{1, 3, 5}, {2, 4, 6}, {3, 5, 0}, {4, 6, 1}, {5, 0, 2}, {6, 1, 3},
        {0, 2, 4}, {1, 3, 5}, {0, 2, 4}, {1, 3, 5}, {0, 2, 4}] := by rfl

/-- Pointwise evaluation of `cycleElevenThreeTable`. -/
@[simp]
theorem cycleElevenThreeTable_apply (v : Fin 11) :
    cycleElevenThreeTable v =
      ![{1, 3, 5}, {2, 4, 6}, {3, 5, 0}, {4, 6, 1}, {5, 0, 2}, {6, 1, 3},
        {0, 2, 4}, {1, 3, 5}, {0, 2, 4}, {1, 3, 5}, {0, 2, 4}] v := by rfl

private lemma cycleElevenThreeTable_eq_case1 (v : Fin 11) :
    cycleElevenThreeTable v = cycleCase1Label 3 5 v := by
  fin_cases v <;> decide

/-- Verification of the explicit `(3, 1)`-radio labeling of `C_{11}` with span `6` and
`λ_1^3(C_{11}) = 6`. -/
theorem tableT1m1_cycleGraph_eleven_three :
    (cycleGraph 11).IsMultiRadioLabeling 3 1 cycleElevenThreeTable ∧
      radioSpan cycleElevenThreeTable = 6 ∧
      (cycleGraph 11).multiRadioNumber 3 1 = 6 := by
  have hfun : cycleElevenThreeTable = cycleCase1Label 3 5 := funext cycleElevenThreeTable_eq_case1
  have hlab : (cycleGraph 11).IsMultiRadioLabeling 3 1 cycleElevenThreeTable := by
    rw [hfun]
    exact cycleCase1Label_isMultiRadioLabeling (m := 3) (p := 5) (by omega) (by omega)
  have hnum : (cycleGraph 11).multiRadioNumber 3 1 = 6 := by
    have h := (cycleGraph_multiRadioNumber_one (n := 11) (m := 3) (by omega) (by omega)).2
    have hne : ¬ Even 11 := by decide
    rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne)] at h
    norm_num at h
    exact h
  have hspan_le : radioSpan cycleElevenThreeTable ≤ 6 :=
    radioSpan_le_of_mem_le fun v c hc ↦ by
      rw [cycleElevenThreeTable_eq_case1] at hc
      exact cycleCase1Label_le (m := 3) (p := 5) (by omega) v hc
  have hspan_ge : 6 ≤ radioSpan cycleElevenThreeTable := by
    have h0 : 0 ∈ cycleElevenThreeTable 2 := by decide
    have h6 : 6 ∈ cycleElevenThreeTable 1 := by decide
    simpa using sub_le_radioSpan_of_mem h0 h6
  exact ⟨hlab, le_antisymm hspan_le hspan_ge, hnum⟩

/-- Explicit `(6, 1)`-radio labeling of `C_7` of span `13`. -/
def cycleSevenSixTable : Fin 7 → Finset ℕ :=
  ![{0, 2, 4, 7, 9, 11}, {1, 3, 5, 8, 10, 12}, {2, 4, 6, 9, 11, 13},
    {0, 3, 5, 7, 10, 12}, {1, 4, 6, 8, 11, 13}, {0, 2, 5, 7, 9, 12},
    {1, 3, 6, 8, 10, 13}]

/-- Definitional unfolding of `cycleSevenSixTable`. -/
theorem cycleSevenSixTable_def :
    cycleSevenSixTable =
      ![{0, 2, 4, 7, 9, 11}, {1, 3, 5, 8, 10, 12}, {2, 4, 6, 9, 11, 13},
        {0, 3, 5, 7, 10, 12}, {1, 4, 6, 8, 11, 13}, {0, 2, 5, 7, 9, 12},
        {1, 3, 6, 8, 10, 13}] := by rfl

/-- Pointwise evaluation of `cycleSevenSixTable`. -/
@[simp]
theorem cycleSevenSixTable_apply (v : Fin 7) :
    cycleSevenSixTable v =
      ![{0, 2, 4, 7, 9, 11}, {1, 3, 5, 8, 10, 12}, {2, 4, 6, 9, 11, 13},
        {0, 3, 5, 7, 10, 12}, {1, 4, 6, 8, 11, 13}, {0, 2, 5, 7, 9, 12},
        {1, 3, 6, 8, 10, 13}] v := by rfl

private lemma cycleSevenSixTable_eq_case2 (v : Fin 7) :
    cycleSevenSixTable v = cycleCase2Label 6 3 v := by
  fin_cases v <;> decide

/-- Verification of the explicit `(6, 1)`-radio labeling of `C_7` with span `13` and
`λ_1^6(C_7) = 13`. -/
theorem tableT1m1_cycleGraph_seven_six :
    (cycleGraph 7).IsMultiRadioLabeling 6 1 cycleSevenSixTable ∧
      radioSpan cycleSevenSixTable = 13 ∧
      (cycleGraph 7).multiRadioNumber 6 1 = 13 := by
  have hfun : cycleSevenSixTable = cycleCase2Label 6 3 := funext cycleSevenSixTable_eq_case2
  have hlab : (cycleGraph 7).IsMultiRadioLabeling 6 1 cycleSevenSixTable := by
    rw [hfun]
    exact cycleCase2Label_isMultiRadioLabeling (m := 6) (p := 3) (by omega)
  have hnum : (cycleGraph 7).multiRadioNumber 6 1 = 13 := by
    have h := (cycleGraph_multiRadioNumber_one (n := 7) (m := 6) (by omega) (by omega)).2
    have hne : ¬ Even 7 := by decide
    rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hne)] at h
    norm_num at h
    exact h
  have hspan_le : radioSpan cycleSevenSixTable ≤ 13 :=
    radioSpan_le_of_mem_le fun v c hc ↦ by
      rw [cycleSevenSixTable_eq_case2] at hc
      have h := cycleCase2Label_le (m := 6) (p := 3) (by omega) (by omega) v hc
      norm_num at h
      exact h
  have hspan_ge : 13 ≤ radioSpan cycleSevenSixTable := by
    have h0 : 0 ∈ cycleSevenSixTable 0 := by decide
    have h13 : 13 ∈ cycleSevenSixTable 2 := by decide
    simpa using sub_le_radioSpan_of_mem h0 h13
  exact ⟨hlab, le_antisymm hspan_le hspan_ge, hnum⟩

end CycleGraphs

end Papers.arxiv_2610_25863
