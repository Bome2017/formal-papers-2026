module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey

public import Papers.arxiv_2608_12673.ZmmwyLower
import Papers.arxiv_2608_12673.ZmmwyGoodman
import Papers.arxiv_2608_12673.ZmmwyUpperBase
import Mathlib.Tactic.Ring

/-!
# Gallai–Ramsey Numbers for Small Books `B_n` (`2 ≤ n ≤ 5`)

This module completes the proof of the Zou–Mao–Magnant–Wang–Ye theorem (`\cite{ZMMWY}`,
Section 1, lines 138–141 of `arXiv:2608.12673`), establishing the exact `t`-color Gallai–Ramsey
number of `bookGraph n` for all `1 ≤ t` and `2 ≤ n ≤ 5`.

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `upper_inv_gallai`: double strong-induction upper bound on vertex subsets avoiding monochromatic
  `bookGraph n` under Gallai `t`-colorings (`2 ≤ n ≤ 5`).
- `gallaiRamseyNumber_bookGraph_of_le_five`: exact closed form for
  `gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) (bookGraph n)` when `1 ≤ t`, `2 ≤ n`, and
  `n ≤ 5`.

## Source correspondence & errata

Corresponds to Theorem `\cite{ZMMWY}` (Section 1, lines 138–141) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

private lemma top_get_congr_local {U κ : Type*} (C : TopEdgeLabeling U κ) {a₁ a₂ b₁ b₂ : U}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by subst ha hb; rfl

/-- Double strong-induction upper bound for Gallai `t`-colorings avoiding `bookGraph n`
(`2 ≤ n ≤ 5`). -/
theorem upper_inv_gallai {V : Type*} {t n : ℕ}
    (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (C : TopEdgeLabeling V (Fin t)) (hC : C.IsGallaiColoring)
    (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c)) :
    ∀ (m s : ℕ) (S U : Finset (Fin t)) (R : Finset V) (T : Fin t → Finset V),
      S.card + U.card = m → S.card = s →
      2 ≤ m → Disjoint S U →
      (∀ c ∈ U, (T c).Nonempty ∧ (T c).card ≤ n - 1 ∧ Disjoint (T c) R) →
      (∀ c₁ ∈ U, ∀ c₂ ∈ U, c₁ ≠ c₂ → Disjoint (T c₁) (T c₂)) →
      (∀ u ∈ R, ∀ v ∈ R, ∀ huv : u ≠ v, C.get u v huv ∈ S ∪ U) →
      (∀ c ∈ U, ∀ x ∈ T c, ∀ v ∈ R, ∃ h : x ≠ v, C.get x v h = c) →
      R.card + ∑ c ∈ U, (T c).card ≤
        zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) m := by
  classical
  let Rn := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
  have hR_lb : 4 * n + 1 ≤ Rn := four_mul_add_one_le_edgeRamseyNumber₂_bookGraph hn2 hn5
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih_m =>
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih_s =>
      intro S U R T hm hs hm2 hdisj hT hTdisj hcolR hTR
      by_cases hm_eq : m = 2
      · subst hm_eq
        exact upper_inv_m_two hn2 hn5 C hfree S U R T hm hdisj hT hcolR hTR
      have hm3 : 3 ≤ m := by omega
      by_cases hR1 : R.card ≤ 1
      · have hT_sum : ∑ c ∈ U, (T c).card ≤ U.card * (n - 1) :=
          (Finset.sum_le_sum fun c hc ↦ (hT c hc).2.1).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
        have h1 : U.card * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
        have h2 : R.card + ∑ c ∈ U, (T c).card ≤ 2 * m * (n - 1) + 1 := by
          have : m * (n - 1) ≤ 2 * m * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
          omega
        exact h2.trans
          (two_mul_mul_pred_add_one_le_zmmwyCap (n := n) (R := Rn)
            (by omega) (by omega) m hm3)
      have hR2 : 2 ≤ R.card := by omega
      by_cases hs0 : s = 0
      · have hU_eq : U.card = m := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        have hdeg : ∀ c ∈ U,
            (R.filter (fun w ↦ ∃ h : v ≠ w, C.get v w h = c)).card ≤ n - 1 := by
          intro c hc
          obtain ⟨x, hx⟩ := (hT c hc).1
          obtain ⟨hxv, hcxv⟩ := hTR c hc x hx v hv
          refine commonNeighbors_card_le_of_free hfree hxv hcxv fun w hw ↦ ?_
          obtain ⟨hwR, hvw, hcvw⟩ := Finset.mem_filter.mp hw
          obtain ⟨hxw, hcxw⟩ := hTR c hc x hx w hwR
          exact ⟨hxw, hvw, hcxw, hcvw⟩
        have hcov : R.erase v ⊆
            U.biUnion (fun c ↦ R.filter (fun w ↦ ∃ h : v ≠ w, C.get v w h = c)) := by
          intro w hw
          obtain ⟨hvw, hwR⟩ := Finset.mem_erase.mp hw
          have hmem := hcolR v hv w hwR hvw.symm
          have hSe : S = ∅ := Finset.card_eq_zero.mp (hs.trans hs0)
          rw [hSe, Finset.empty_union] at hmem
          exact Finset.mem_biUnion.mpr ⟨C.get v w hvw.symm, hmem,
            Finset.mem_filter.mpr ⟨hwR, hvw.symm, rfl⟩⟩
        have hRe : R.card - 1 ≤ ∑ c ∈ U,
            (R.filter (fun w ↦ ∃ h : v ≠ w, C.get v w h = c)).card := by
          rw [← Finset.card_erase_of_mem hv]
          exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hR_le : R.card ≤ U.card * (n - 1) + 1 := by
          have hs_le : ∑ c ∈ U, (R.filter (fun w ↦ ∃ h : v ≠ w, C.get v w h = c)).card ≤
              U.card * (n - 1) :=
            (Finset.sum_le_sum hdeg).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
          omega
        have hT_sum : ∑ c ∈ U, (T c).card ≤ U.card * (n - 1) :=
          (Finset.sum_le_sum fun c hc ↦ (hT c hc).2.1).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
        rw [hU_eq] at hR_le hT_sum
        have : m * (n - 1) + m * (n - 1) = 2 * m * (n - 1) := by ring
        exact (by omega : R.card + ∑ c ∈ U, (T c).card ≤ 2 * m * (n - 1) + 1).trans
          (two_mul_mul_pred_add_one_le_zmmwyCap (n := n) (R := Rn)
            (by omega) (by omega) m hm3)
      have hs1 : 1 ≤ s := by omega
      let embR : ↥R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let CR := C.pullback embR
      obtain ⟨k, block, c₀, c₁, B, hmin⟩ :=
        TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition
          (hC.pullback embR) (by simpa [Fintype.card_coe] using hR2)
      have hP := hmin.isIndexedGallaiPartition
      have hk_ne3 := hmin.card_ne_three
      have hk2 := hP.two_le
      rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
      · exact upper_inv_k_two hn2 hn5 C hfree S U R T hm hs hm3 hdisj hT hTdisj hcolR hTR
          ih_m ih_s hP
      · let X : Fin k → Finset V := fun i ↦ (blockFiber block i).map embR
        have hX_sub : ∀ i, X i ⊆ R := fun i w hw ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw; exact u.2
        have hX_ne : ∀ i, (X i).Nonempty := fun i ↦
          (hP.blockFiber_nonempty i).map (f := embR)
        have hX_disj : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij ↦
          (Finset.disjoint_map embR).mpr (disjoint_blockFiber block hij)
        have hX_sum : ∑ i : Fin k, (X i).card = R.card := by
          simp_rw [X, Finset.card_map]
          simpa [Fintype.card_coe] using sum_card_blockFiber_eq block
        obtain ⟨hc_ne, hB_both⟩ := hmin.exists_adj_both_colors (by omega : 3 ≤ k)
        have hcross_V : ∀ {i j : Fin k} (hij : i ≠ j), ∀ u ∈ X i, ∀ v ∈ X j,
            ∃ h : u ≠ v, C.get u v h = if B.get i j hij = 0 then c₀ else c₁ := by
          intro i j hij u hu v hv
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
          have hb : block u' ≠ block v' := by
            rw [mem_blockFiber.mp hu', mem_blockFiber.mp hv']; exact hij
          have huv' : u' ≠ v' := fun h ↦ hb (congrArg block h)
          have hEq := hP.get_eq huv' hb
          refine ⟨embR.injective.ne huv', ?_⟩
          change CR.get u' v' huv' = _
          change CR.get u' v' huv' = _ at hEq
          rw [hEq, top_get_congr_local B hb hij (mem_blockFiber.mp hu') (mem_blockFiber.mp hv')]
        by_cases hcU : c₀ ∈ U ∨ c₁ ∈ U
        · rw [← hm]
          exact upper_inv_base_in_U hn2 hR_lb C hfree S U R T (by omega) (by omega) hT hTR hk4
            X hX_sub hX_ne hX_disj hX_sum B c₀ c₁ hB_both hcross_V hcU
        push Not at hcU
        have hc0S : c₀ ∈ S := by
          let i₀ : Fin k := ⟨0, by omega⟩
          obtain ⟨j, hij, hB0⟩ := (hB_both i₀).1
          obtain ⟨u, hu⟩ := hX_ne i₀; obtain ⟨v, hv⟩ := hX_ne j
          obtain ⟨huv, hcu⟩ := hcross_V hij u hu v hv
          rw [hB0] at hcu
          have hmem := hcolR u (hX_sub i₀ hu) v (hX_sub j hv) huv
          rw [hcu] at hmem
          exact (Finset.mem_union.mp hmem).resolve_right hcU.1
        have hc1S : c₁ ∈ S := by
          let i₀ : Fin k := ⟨0, by omega⟩
          obtain ⟨j, hij, hB1⟩ := (hB_both i₀).2
          obtain ⟨u, hu⟩ := hX_ne i₀; obtain ⟨v, hv⟩ := hX_ne j
          obtain ⟨huv, hcu⟩ := hcross_V hij u hu v hv
          have hB1' : B.get i₀ j hij ≠ 0 := by rw [hB1]; decide
          simp only [hB1', ↓reduceIte] at hcu
          have hmem := hcolR u (hX_sub i₀ hu) v (hX_sub j hv) huv
          rw [hcu] at hmem
          exact (Finset.mem_union.mp hmem).resolve_right hcU.2
        let col2 : Fin 2 → Fin t := fun a ↦ if a = 0 then c₀ else c₁
        let Nadj : Fin 2 → Fin k → Finset (Fin k) := fun a i ↦
          Finset.univ.filter (fun j ↦ ∃ hij : i ≠ j, B.get i j hij = a)
        let Vadj : Fin 2 → Fin k → Finset V := fun a i ↦ (Nadj a i).biUnion X
        have hV_disj01 : ∀ i, Disjoint (Vadj 0 i) (Vadj 1 i) := fun i ↦
          Finset.disjoint_left.mpr fun w hw0 hw1 ↦ by
            obtain ⟨j₀, hj₀, hwx0⟩ := Finset.mem_biUnion.mp hw0
            obtain ⟨j₁, hj₁, hwx1⟩ := Finset.mem_biUnion.mp hw1
            by_cases hEq : j₀ = j₁
            · subst hEq
              obtain ⟨_, hb0⟩ := (Finset.mem_filter.mp hj₀).2
              obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp hj₁).2
              rw [hb0] at hb1; exact absurd hb1 (by decide)
            · exact Finset.disjoint_left.mp (hX_disj j₀ j₁ hEq) hwx0 hwx1
        have hV_disjX : ∀ a i, Disjoint (X i) (Vadj a i) := fun a i ↦
          Finset.disjoint_left.mpr fun w hwi hwV ↦ by
            obtain ⟨j, hj, hwj⟩ := Finset.mem_biUnion.mp hwV
            exact Finset.disjoint_left.mp
              (hX_disj i j (Finset.mem_filter.mp hj).2.1) hwi hwj
        have hV_sub : ∀ a i, Vadj a i ⊆ R := fun a i ↦
          Finset.biUnion_subset.mpr fun j _ ↦ hX_sub j
        have hV_ne : ∀ a i, (Vadj a i).Nonempty := fun a i ↦ by
          rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
          · obtain ⟨j, hij, hb⟩ := (hB_both i).1
            obtain ⟨w, hw⟩ := hX_ne j
            exact ⟨w, Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hb⟩, hw⟩⟩
          · obtain ⟨j, hij, hb⟩ := (hB_both i).2
            obtain ⟨w, hw⟩ := hX_ne j
            exact ⟨w, Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hb⟩, hw⟩⟩
        have hV_sum : ∀ i, (X i).card + (Vadj 0 i).card + (Vadj 1 i).card = R.card := fun i ↦ by
          have hdisjN : Disjoint (Nadj 0 i) (Nadj 1 i) := Finset.disjoint_left.mpr fun j h0 h1 ↦ by
            obtain ⟨_, hb0⟩ := (Finset.mem_filter.mp h0).2
            obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp h1).2
            rw [hb0] at hb1; exact absurd hb1 (by decide)
          have hdisjXi : Disjoint ({i} : Finset (Fin k)) (Nadj 0 i ∪ Nadj 1 i) :=
            Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
              rw [Finset.mem_singleton] at hj1; subst hj1
              rcases Finset.mem_union.mp hj2 with h | h <;>
                exact (Finset.mem_filter.mp h).2.1 rfl
          have hunionN : ({i} : Finset (Fin k)) ∪ (Nadj 0 i ∪ Nadj 1 i) = Finset.univ := by
            ext j
            dsimp only [Nadj]
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases hij : i = j
            · exact Or.inl hij.symm
            · have := (B.get i j hij).2
              rcases (by omega : (B.get i j hij).1 = 0 ∨ (B.get i j hij).1 = 1) with hb | hb
              · exact Or.inr (Or.inl ⟨hij, Fin.ext hb⟩)
              · exact Or.inr (Or.inr ⟨hij, Fin.ext hb⟩)
          have hcardV : ∀ a, (Vadj a i).card = ∑ j ∈ Nadj a i, (X j).card := fun a ↦
            Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy
          rw [hcardV 0, hcardV 1, ← hX_sum, ← hunionN, Finset.sum_union hdisjXi,
            Finset.sum_union hdisjN, Finset.sum_singleton, add_assoc]
        have hV_cross : ∀ a i, ∀ x ∈ Vadj a i, ∀ v ∈ X i,
            ∃ h : x ≠ v, C.get x v h = col2 a := fun a i x hx v hv ↦ by
          obtain ⟨j, hj, hxX⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨hij, hb⟩ := (Finset.mem_filter.mp hj).2
          obtain ⟨hxv, hcxv⟩ := hcross_V hij.symm x hxX v hv
          rw [EdgeLabeling.get_comm (C := B) j i hij] at hb
          rw [hb] at hcxv
          exact ⟨hxv, hcxv⟩
        have hV_bnd : ∀ a i, (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = col2 a) →
            (Vadj a i).card ≤ n - 1 := fun a i ⟨u, hu, v, hv, huv, hcuv⟩ ↦
          commonNeighbors_card_le_of_free hfree huv hcuv fun w hw ↦ by
            obtain ⟨h1, hc1⟩ := hV_cross a i w hw u hu
            obtain ⟨h2, hc2⟩ := hV_cross a i w hw v hv
            rw [EdgeLabeling.get_comm] at hc1 hc2
            exact ⟨h1.symm, h2.symm, hc1, hc2⟩
        by_cases hSubA : ∃ i : Fin k,
            (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = c₀) ∧
            (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = c₁)
        · obtain ⟨i, hi0, hi1⟩ := hSubA
          have hV0_le := hV_bnd 0 i hi0
          have hV1_le := hV_bnd 1 i hi1
          let S' := (S.erase c₀).erase c₁
          let U' := insert c₀ (insert c₁ U)
          let T' : Fin t → Finset V := fun d ↦
            if d = c₀ then Vadj 0 i else if d = c₁ then Vadj 1 i else T d
          have hc1_Se : c₁ ∈ S.erase c₀ := Finset.mem_erase.mpr ⟨hc_ne.symm, hc1S⟩
          have hm' : S'.card + U'.card = m := by
            rw [Finset.card_erase_of_mem hc1_Se, Finset.card_erase_of_mem hc0S,
              Finset.card_insert_of_notMem (by simp [hc_ne, hcU.1]),
              Finset.card_insert_of_notMem hcU.2]
            have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
            omega
          have hs' : S'.card = s - 2 := by
            rw [Finset.card_erase_of_mem hc1_Se, Finset.card_erase_of_mem hc0S, hs]; omega
          have hih := ih_s (s - 2) (by
            have : 2 ≤ s := hs ▸ Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩; omega)
            S' U' (X i) T' hm' hs' hm2
            (Finset.disjoint_insert_right.mpr ⟨Finset.mem_erase.not.mpr (by simp),
              Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase _ _,
                hdisj.mono_left ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩)
            (fun d hd ↦ by
              rcases Finset.mem_insert.mp hd with hdc0 | hd'
              · have hTeq : T' d = Vadj 0 i := by simp [T', hdc0]
                rw [hTeq]; exact ⟨hV_ne 0 i, hV0_le, (hV_disjX 0 i).symm⟩
              · rcases Finset.mem_insert.mp hd' with hdc1 | hdU
                · have hTeq : T' d = Vadj 1 i := by simp [T', hdc1, hc_ne.symm]
                  rw [hTeq]; exact ⟨hV_ne 1 i, hV1_le, (hV_disjX 1 i).symm⟩
                · have hne0 : d ≠ c₀ := fun h ↦ hcU.1 (h ▸ hdU)
                  have hne1 : d ≠ c₁ := fun h ↦ hcU.2 (h ▸ hdU)
                  have hTeq : T' d = T d := by simp [T', hne0, hne1]
                  rw [hTeq]
                  exact ⟨(hT d hdU).1, (hT d hdU).2.1, (hT d hdU).2.2.mono_right (hX_sub i)⟩)
            (fun d₁ hd₁ d₂ hd₂ hne ↦ by
              have getT : ∀ d, (d = c₀ → T' d = Vadj 0 i) ∧
                  (d = c₁ → T' d = Vadj 1 i) ∧ (d ∈ U → T' d = T d) := fun d ↦
                ⟨fun h ↦ by simp [T', h], fun h ↦ by simp [T', h, hc_ne.symm],
                 fun hdU ↦ by
                   have h0 : d ≠ c₀ := fun h ↦ hcU.1 (h ▸ hdU)
                   have h1 : d ≠ c₁ := fun h ↦ hcU.2 (h ▸ hdU)
                   simp [T', h0, h1]⟩
              rcases Finset.mem_insert.mp hd₁ with h10 | hd₁' <;>
                rcases Finset.mem_insert.mp hd₂ with h20 | hd₂'
              · exact absurd (h10.trans h20.symm) hne
              · rcases Finset.mem_insert.mp hd₂' with h21 | hd₂U
                · rw [(getT d₁).1 h10, (getT d₂).2.1 h21]; exact hV_disj01 i
                · rw [(getT d₁).1 h10, (getT d₂).2.2 hd₂U]
                  exact ((hT d₂ hd₂U).2.2.mono_right (hV_sub 0 i)).symm
              · rcases Finset.mem_insert.mp hd₁' with h11 | hd₁U
                · rw [(getT d₁).2.1 h11, (getT d₂).1 h20]; exact (hV_disj01 i).symm
                · rw [(getT d₁).2.2 hd₁U, (getT d₂).1 h20]
                  exact (hT d₁ hd₁U).2.2.mono_right (hV_sub 0 i)
              · rcases Finset.mem_insert.mp hd₁' with h11 | hd₁U <;>
                  rcases Finset.mem_insert.mp hd₂' with h21 | hd₂U
                · exact absurd (h11.trans h21.symm) hne
                · rw [(getT d₁).2.1 h11, (getT d₂).2.2 hd₂U]
                  exact ((hT d₂ hd₂U).2.2.mono_right (hV_sub 1 i)).symm
                · rw [(getT d₁).2.2 hd₁U, (getT d₂).2.1 h21]
                  exact (hT d₁ hd₁U).2.2.mono_right (hV_sub 1 i)
                · rw [(getT d₁).2.2 hd₁U, (getT d₂).2.2 hd₂U]
                  exact hTdisj d₁ hd₁U d₂ hd₂U hne)
            (fun u hu v hv huv ↦ by
              have hmem := hcolR u (hX_sub i hu) v (hX_sub i hv) huv
              have heq_U : S' ∪ U' = S ∪ U := by
                ext d; simp only [S', U', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (⟨_, _, hS⟩ | rfl | rfl | hU)
                  exacts [Or.inl hS, Or.inl hc0S, Or.inl hc1S, Or.inr hU]
                · rintro (hS | hU)
                  · by_cases h0 : d = c₀; · exact Or.inr (Or.inl h0)
                    by_cases h1 : d = c₁; · exact Or.inr (Or.inr (Or.inl h1))
                    exact Or.inl ⟨h1, h0, hS⟩
                  · exact Or.inr (Or.inr (Or.inr hU))
              rw [heq_U]; exact hmem)
            (fun d hd x hx v hv ↦ by
              rcases Finset.mem_insert.mp hd with hdc0 | hd'
              · have hx' : x ∈ Vadj 0 i := by simpa [T', hdc0] using hx
                rw [hdc0]; exact hV_cross 0 i x hx' v hv
              · rcases Finset.mem_insert.mp hd' with hdc1 | hdU
                · have hx' : x ∈ Vadj 1 i := by simpa [T', hdc1, hc_ne.symm] using hx
                  rw [hdc1]; exact hV_cross 1 i x hx' v hv
                · have hne0 : d ≠ c₀ := fun h ↦ hcU.1 (h ▸ hdU)
                  have hne1 : d ≠ c₁ := fun h ↦ hcU.2 (h ▸ hdU)
                  have hx' : x ∈ T d := by simpa [T', hne0, hne1] using hx
                  exact hTR d hdU x hx' v (hX_sub i hv))
          have hT'_sum : ∑ d ∈ U', (T' d).card =
              (Vadj 0 i).card + (Vadj 1 i).card + ∑ d ∈ U, (T d).card := by
            dsimp [U']
            rw [Finset.sum_insert (by simp [hc_ne, hcU.1]), Finset.sum_insert hcU.2]
            have heq : ∑ d ∈ U, (T' d).card = ∑ d ∈ U, (T d).card :=
              Finset.sum_congr rfl fun d hdU ↦ by
                have h0 : d ≠ c₀ := fun h ↦ hcU.1 (h ▸ hdU)
                have h1 : d ≠ c₁ := fun h ↦ hcU.2 (h ▸ hdU)
                simp [T', h0, h1]
            simp only [T', ↓reduceIte, hc_ne.symm, heq]; ring
          have := hV_sum i
          rw [hT'_sum] at hih
          omega
        have hSubB_aux : ∀ (a : Fin 2) (i : Fin k), n ≤ (X i).card →
            (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = col2 a) →
            R.card + ∑ d ∈ U, (T d).card ≤ zmmwyCap Rn m := by
          intro a i hXn ha_edge
          let a' : Fin 2 := ⟨1 - a.1, by omega⟩
          have hno_a' : ¬ ∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = col2 a' := by
            intro h'
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
            · exact hSubA ⟨i, ha_edge, h'⟩
            · exact hSubA ⟨i, h', ha_edge⟩
          have hVa_le := hV_bnd a i ha_edge
          have hVa'_no : ¬ ∃ u ∈ Vadj a' i, ∃ v ∈ Vadj a' i, ∃ h : u ≠ v,
              C.get u v h = col2 a' := by
            rintro ⟨u, hu, v, hv, huv, hcuv⟩
            have hle : (X i).card ≤ n - 1 :=
              commonNeighbors_card_le_of_free hfree huv hcuv fun w hw ↦ by
                obtain ⟨h1, hc1⟩ := hV_cross a' i u hu w hw
                obtain ⟨h2, hc2⟩ := hV_cross a' i v hv w hw
                exact ⟨h1, h2, hc1, hc2⟩
            omega
          let ca := col2 a; let ca' := col2 a'
          have hca_S : ca ∈ S := by
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;> assumption
          have hca'_S : ca' ∈ S := by
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;> assumption
          have hca_ne : ca ≠ ca' := by
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
            · exact hc_ne
            · exact hc_ne.symm
          have hca_notU : ca ∉ U := by
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
            · exact hcU.1
            · exact hcU.2
          let S₁ := (S.erase ca).erase ca'
          let U₁ := insert ca U
          let T₁ : Fin t → Finset V := fun d ↦ if d = ca then Vadj a i else T d
          have hca'_Se : ca' ∈ S.erase ca := Finset.mem_erase.mpr ⟨hca_ne.symm, hca'_S⟩
          have hm1 : S₁.card + U₁.card = m - 1 := by
            rw [Finset.card_erase_of_mem hca'_Se, Finset.card_erase_of_mem hca_S,
              Finset.card_insert_of_notMem hca_notU]
            have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨ca, hca_S, ca', hca'_S, hca_ne⟩
            omega
          have hih1 := ih_m (m - 1) (by omega) S₁.card S₁ U₁ (X i) T₁ hm1 rfl (by omega)
            (Finset.disjoint_insert_right.mpr ⟨Finset.mem_erase.not.mpr (by simp),
              hdisj.mono_left ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩)
            (fun d hd ↦ by
              rcases Finset.mem_insert.mp hd with hca | hdU
              · have hTeq : T₁ d = Vadj a i := by simp [T₁, hca]
                rw [hTeq]; exact ⟨hV_ne a i, hVa_le, (hV_disjX a i).symm⟩
              · have hne : d ≠ ca := fun h ↦ hca_notU (h ▸ hdU)
                have hTeq : T₁ d = T d := by simp [T₁, hne]
                rw [hTeq]
                exact ⟨(hT d hdU).1, (hT d hdU).2.1, (hT d hdU).2.2.mono_right (hX_sub i)⟩)
            (fun d₁ hd₁ d₂ hd₂ hne ↦ by
              have getT : ∀ d, (d = ca → T₁ d = Vadj a i) ∧ (d ∈ U → T₁ d = T d) := fun d ↦
                ⟨fun h ↦ by simp [T₁, h], fun hdU ↦ by
                  have hne' : d ≠ ca := fun h ↦ hca_notU (h ▸ hdU)
                  simp [T₁, hne']⟩
              rcases Finset.mem_insert.mp hd₁ with h1 | hd₁U <;>
                rcases Finset.mem_insert.mp hd₂ with h2 | hd₂U
              · exact absurd (h1.trans h2.symm) hne
              · rw [(getT d₁).1 h1, (getT d₂).2 hd₂U]
                exact ((hT d₂ hd₂U).2.2.mono_right (hV_sub a i)).symm
              · rw [(getT d₁).2 hd₁U, (getT d₂).1 h2]
                exact (hT d₁ hd₁U).2.2.mono_right (hV_sub a i)
              · rw [(getT d₁).2 hd₁U, (getT d₂).2 hd₂U]
                exact hTdisj d₁ hd₁U d₂ hd₂U hne)
            (fun u hu v hv huv ↦ by
              have hmem := hcolR u (hX_sub i hu) v (hX_sub i hv) huv
              by_cases hu_ca : C.get u v huv = ca
              · exact Finset.mem_union_right _ (hu_ca ▸ Finset.mem_insert_self ca U)
              · have hu_ca' : C.get u v huv ≠ ca' := fun h ↦ hno_a' ⟨u, hu, v, hv, huv, h⟩
                rcases Finset.mem_union.mp hmem with hS' | hU'
                · exact Finset.mem_union_left _
                    (Finset.mem_erase.mpr ⟨hu_ca', Finset.mem_erase.mpr ⟨hu_ca, hS'⟩⟩)
                · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hU'))
            (fun d hd x hx v hv ↦ by
              rcases Finset.mem_insert.mp hd with hca | hdU
              · have hx' : x ∈ Vadj a i := by simpa [T₁, hca] using hx
                rw [hca]; exact hV_cross a i x hx' v hv
              · have hne : d ≠ ca := fun h ↦ hca_notU (h ▸ hdU)
                have hx' : x ∈ T d := by simpa [T₁, hne] using hx
                exact hTR d hdU x hx' v (hX_sub i hv))
          have hT₁_sum : ∑ d ∈ U₁, (T₁ d).card = (Vadj a i).card + ∑ d ∈ U, (T d).card := by
            dsimp [U₁]; rw [Finset.sum_insert hca_notU]
            have heq : ∑ d ∈ U, (T₁ d).card = ∑ d ∈ U, (T d).card :=
              Finset.sum_congr rfl fun d hdU ↦ by
                have hne : d ≠ ca := fun h ↦ hca_notU (h ▸ hdU)
                simp [T₁, hne]
            simp [T₁, heq]
          rw [hT₁_sum] at hih1
          have hih2 := ih_m (m - 1) (by omega) (S.erase ca').card (S.erase ca') U (Vadj a' i) T
            (by rw [Finset.card_erase_of_mem hca'_S]; omega) rfl (by omega)
            (hdisj.mono_left (Finset.erase_subset _ _))
            (fun d hd ↦ ⟨(hT d hd).1, (hT d hd).2.1, (hT d hd).2.2.mono_right (hV_sub a' i)⟩)
            hTdisj
            (fun u hu v hv huv ↦ by
              have hmem := hcolR u (hV_sub a' i hu) v (hV_sub a' i hv) huv
              have hu_ca' : C.get u v huv ≠ ca' := fun h ↦ hVa'_no ⟨u, hu, v, hv, huv, h⟩
              rcases Finset.mem_union.mp hmem with hS' | hU'
              · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hu_ca', hS'⟩)
              · exact Finset.mem_union_right _ hU')
            (fun d hd x hx v hv ↦ hTR d hd x hx v (hV_sub a' i hv))
          have hR_split : R.card = (X i).card + (Vadj a i).card + (Vadj a' i).card := by
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
            · exact (hV_sum i).symm
            · have := hV_sum i; dsimp [a']; omega
          have h2cap := two_mul_zmmwyCap_le (R := Rn) (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at h2cap
          dsimp only [Rn] at *
          omega
        by_cases hSubB : ∃ i : Fin k, n ≤ (X i).card ∧
            ((∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = c₀) ∨
             (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = c₁))
        · obtain ⟨i, hXn, h0 | h1⟩ := hSubB
          · exact hSubB_aux 0 i hXn h0
          · exact hSubB_aux 1 i hXn h1
        push Not at hSubB
        let Big := Finset.univ.filter (fun i : Fin k ↦ n ≤ (X i).card)
        have hBig_bnd : ∀ i ∈ Big,
            (m = 3 → (X i).card ≤ n + 1) ∧
            (4 ≤ m → (X i).card + ∑ d ∈ U, (T d).card ≤ zmmwyCap Rn (m - 2)) := by
          intro i hiB
          have hXn : n ≤ (X i).card := (Finset.mem_filter.mp hiB).2
          obtain ⟨hno0, hno1⟩ := hSubB i hXn
          have hcol_Xi : ∀ u ∈ X i, ∀ v ∈ X i, ∀ h : u ≠ v,
              C.get u v h ∈ (S.erase c₀).erase c₁ ∪ U := fun u hu v hv huv ↦ by
            have hmem := hcolR u (hX_sub i hu) v (hX_sub i hv) huv
            rcases Finset.mem_union.mp hmem with hS' | hU'
            · refine Finset.mem_union_left _ (Finset.mem_erase.mpr
                ⟨hno1 u hu v hv huv, Finset.mem_erase.mpr ⟨hno0 u hu v hv huv, hS'⟩⟩)
            · exact Finset.mem_union_right _ hU'
          constructor
          · intro hm_eq
            have hc1_Se : c₁ ∈ S.erase c₀ := Finset.mem_erase.mpr ⟨hc_ne.symm, hc1S⟩
            have hcard1 : ((S.erase c₀).erase c₁ ∪ U).card = 1 := by
              rw [Finset.card_union_of_disjoint (hdisj.mono_left
                ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))),
                Finset.card_erase_of_mem hc1_Se, Finset.card_erase_of_mem hc0S]
              have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
              omega
            obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp hcard1
            by_contra! hgt
            obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
              (by rw [Fintype.card_fin, Fintype.card_coe]; omega :
                Fintype.card (Fin (n + 2)) ≤ Fintype.card ↥(X i))
            let emb2 : Fin (n + 2) ↪ V := e.trans ⟨Subtype.val, Subtype.val_injective⟩
            have hcopy : bookGraph n ⊑ C.labelGraph c₂ := by
              let eBook : (Fin 2 ⊕ Fin n) ≃ Fin (n + 2) :=
                (finSumFinEquiv.trans (finCongr (by omega)))
              refine ⟨⟨⟨emb2 ∘ eBook, fun {u v} huv ↦ ?_⟩, emb2.injective.comp eBook.injective⟩⟩
              have hne_e : eBook u ≠ eBook v := eBook.injective.ne ((bookGraph n).ne_of_adj huv)
              have hmem := hcol_Xi (emb2 (eBook u)) (e (eBook u)).2
                (emb2 (eBook v)) (e (eBook v)).2 (emb2.injective.ne hne_e)
              rw [hc₂_eq, Finset.mem_singleton] at hmem
              exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨emb2.injective.ne hne_e, hmem⟩
            exact hfree c₂ hcopy
          · intro hm4
            have hc1_Se : c₁ ∈ S.erase c₀ := Finset.mem_erase.mpr ⟨hc_ne.symm, hc1S⟩
            have hm' : ((S.erase c₀).erase c₁).card + U.card = m - 2 := by
              rw [Finset.card_erase_of_mem hc1_Se, Finset.card_erase_of_mem hc0S]
              have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
              omega
            exact ih_m (m - 2) (by omega) ((S.erase c₀).erase c₁).card
              ((S.erase c₀).erase c₁) U (X i) T hm' rfl (by omega)
              (hdisj.mono_left ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
              (fun d hd ↦ ⟨(hT d hd).1, (hT d hd).2.1, (hT d hd).2.2.mono_right (hX_sub i)⟩)
              hTdisj hcol_Xi (fun d hd x hx v hv ↦ hTR d hd x hx v (hX_sub i hv))
        have hAll_m3 : m = 3 → ∀ i : Fin k, (X i).card ≤ n + 1 := fun hm3_eq i ↦ by
          by_cases hi : n ≤ (X i).card
          · exact (hBig_bnd i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).1 hm3_eq
          · omega
        have hAll_m4 : 4 ≤ m → ∀ i : Fin k, (X i).card ≤ zmmwyCap Rn (m - 2) := fun hm4 i ↦ by
          by_cases hi : n ≤ (X i).card
          · have := (hBig_bnd i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).2 hm4
            omega
          · have h2 : zmmwyCap Rn 2 ≤ zmmwyCap Rn (m - 2) :=
              zmmwyCap_le_of_le le_rfl (m - 2) (by omega)
            rw [zmmwyCap_two] at h2; omega
        have hT_sum : ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) :=
          (Finset.sum_le_sum fun d hd ↦ (hT d hd).2.1).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul])
        have hU_m3 : m = 3 → U.card ≤ 1 := fun hm3_eq ↦ by
          have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
          omega
        by_cases hk5 : k ≤ 5
        · rcases eq_or_lt_of_le hm3 with rfl | hm4
          · have hR_le : R.card ≤ 5 * (n + 1) := by
              rw [← hX_sum]
              calc ∑ i : Fin k, (X i).card ≤ ∑ _i : Fin k, (n + 1) :=
                    Finset.sum_le_sum fun i _ ↦ hAll_m3 rfl i
                _ = k * (n + 1) := by simp
                _ ≤ 5 * (n + 1) := Nat.mul_le_mul_right (n + 1) hk5
            have hT_le : ∑ d ∈ U, (T d).card ≤ n - 1 := by
              have := hU_m3 rfl
              calc ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) := hT_sum
                _ ≤ 1 * (n - 1) := Nat.mul_le_mul_right (n - 1) this
                _ = n - 1 := one_mul _
            rw [zmmwyCap_three]
            omega
          · by_cases hBig_ne : Big.Nonempty
            · obtain ⟨i₀, hi₀⟩ := hBig_ne
              have hi₀_bnd := (hBig_bnd i₀ hi₀).2 hm4
              have hrest : ∑ i ∈ Finset.univ.erase i₀, (X i).card ≤ 4 * zmmwyCap Rn (m - 2) := by
                calc ∑ i ∈ Finset.univ.erase i₀, (X i).card
                    ≤ ∑ _i ∈ Finset.univ.erase i₀, zmmwyCap Rn (m - 2) :=
                      Finset.sum_le_sum fun i _ ↦ hAll_m4 hm4 i
                  _ = (k - 1) * zmmwyCap Rn (m - 2) := by
                      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                        Finset.card_fin, smul_eq_mul]
                  _ ≤ 4 * zmmwyCap Rn (m - 2) := Nat.mul_le_mul_right _ (by omega)
              have hsplit : R.card = (X i₀).card + ∑ i ∈ Finset.univ.erase i₀, (X i).card := by
                rw [← hX_sum, ← Finset.add_sum_erase Finset.univ (fun i ↦ (X i).card)
                  (Finset.mem_univ i₀)]
              rw [show m = (m - 2) + 2 by omega, zmmwyCap_add_two (by omega)]
              dsimp only [Rn] at *
              omega
            · have hSmall : ∀ i : Fin k, (X i).card ≤ n - 1 := fun i ↦ by
                by_contra! hi
                exact hBig_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
              have hR_le : R.card ≤ 5 * (n - 1) := by
                rw [← hX_sum]
                calc ∑ i : Fin k, (X i).card ≤ ∑ _i : Fin k, (n - 1) :=
                      Finset.sum_le_sum fun i _ ↦ hSmall i
                  _ = k * (n - 1) := by simp
                  _ ≤ 5 * (n - 1) := Nat.mul_le_mul_right (n - 1) hk5
              have hU_le : U.card ≤ m - 2 := by
                have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
                omega
              have htot : R.card + ∑ d ∈ U, (T d).card ≤ (m + 3) * (n - 1) := by
                have h1 : (U.card + 5) * (n - 1) ≤ (m + 3) * (n - 1) :=
                  Nat.mul_le_mul_right (n - 1) (by omega)
                have : 5 * (n - 1) + U.card * (n - 1) = (U.card + 5) * (n - 1) := by ring
                omega
              have hm_le : (m + 3) * (n - 1) ≤ 2 * m * (n - 1) + 1 := by
                have : (m + 3) * (n - 1) ≤ (2 * m) * (n - 1) :=
                  Nat.mul_le_mul_right (n - 1) (by omega)
                omega
              exact (htot.trans hm_le).trans
                (two_mul_mul_pred_add_one_le_zmmwyCap (n := n) (R := Rn)
                  (by omega) (by omega) m hm3)
        · have hk6 : 6 ≤ k := by omega
          by_cases hBig_ne : Big.Nonempty
          · exact upper_inv_big_six hn2 hR_lb C hfree U R T hm3 hT_sum hU_m3 hk6 X hX_ne
              hX_disj B c₀ c₁ hcross_V Nadj Vadj (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hV_sum
              Big (fun i ↦ by simp [Big]) hBig_bnd hAll_m3 hAll_m4 hBig_ne
          · have hSmall : ∀ i : Fin k, (X i).card ≤ n - 1 := fun i ↦ by
              by_contra! hi
              exact hBig_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩⟩
            have hB_free : ∀ a : Fin 2, (bookGraph n).Free (B.labelGraph a) := fun a ⟨g⟩ ↦ by
              let rep : Fin k → V := fun i ↦ Classical.choose (hX_ne i)
              have hrep_mem : ∀ i, rep i ∈ X i := fun i ↦ Classical.choose_spec (hX_ne i)
              have hrep_inj : Function.Injective rep := fun i j hEq ↦ by
                by_contra hne
                exact Finset.disjoint_left.mp (hX_disj i j hne) (hrep_mem i) (hEq ▸ hrep_mem j)
              refine hfree (col2 a) ⟨⟨⟨fun v ↦ rep (g v), fun {u v} huv ↦ ?_⟩,
                hrep_inj.comp g.injective⟩⟩
              obtain ⟨hne, hB_a⟩ := (TopEdgeLabeling.labelGraph_adj (g u) (g v)).mp
                (g.toHom.map_adj huv)
              obtain ⟨hruv, hcuv⟩ := hcross_V hne (rep (g u)) (hrep_mem (g u))
                (rep (g v)) (hrep_mem (g v))
              rw [hB_a] at hcuv
              exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨hruv, hcuv⟩
            rcases eq_or_lt_of_le hm3 with rfl | hm4
            · have hcn_B : ∀ (a : Fin 2) ⦃i j : Fin k⦄, (B.labelGraph a).Adj i j →
                  ∑ l ∈ (B.labelGraph a).neighborFinset i ∩ (B.labelGraph a).neighborFinset j,
                    (X l).card ≤ n - 1 := fun a i j hij ↦ by
                obtain ⟨hji, hB_a⟩ := (TopEdgeLabeling.labelGraph_adj i j).mp hij
                obtain ⟨u, hu⟩ := hX_ne i; obtain ⟨v, hv⟩ := hX_ne j
                obtain ⟨huv, hcuv⟩ := hcross_V hji u hu v hv
                rw [hB_a] at hcuv
                have hbi_le := commonNeighbors_card_le_of_free hfree huv hcuv (S :=
                  ((B.labelGraph a).neighborFinset i ∩ (B.labelGraph a).neighborFinset j).biUnion
                    X) fun w hw ↦ by
                  obtain ⟨l, hl, hwX⟩ := Finset.mem_biUnion.mp hw
                  obtain ⟨hli, hlj⟩ := Finset.mem_inter.mp hl
                  obtain ⟨hil, hBil⟩ := (TopEdgeLabeling.labelGraph_adj i l).mp
                    (((B.labelGraph a).mem_neighborFinset i l).mp hli)
                  obtain ⟨hjl, hBjl⟩ := (TopEdgeLabeling.labelGraph_adj j l).mp
                    (((B.labelGraph a).mem_neighborFinset j l).mp hlj)
                  obtain ⟨huw, hcuw⟩ := hcross_V hil u hu w hwX
                  obtain ⟨hvw, hcvw⟩ := hcross_V hjl v hv w hwX
                  rw [hBil] at hcuw; rw [hBjl] at hcvw
                  exact ⟨huw, hvw, hcuw, hcvw⟩
                rwa [Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy] at hbi_le
              have hW_le := weighted_goodman_bound B (fun i ↦ (X i).card) (n - 1) hSmall
                (hcn_B 0) (hcn_B 1)
              have hT_le : ∑ d ∈ U, (T d).card ≤ n - 1 := by
                have := hU_m3 rfl
                calc ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) := hT_sum
                  _ ≤ 1 * (n - 1) := Nat.mul_le_mul_right (n - 1) this
                  _ = n - 1 := one_mul _
              rw [hX_sum] at hW_le
              rw [zmmwyCap_three]
              dsimp only [Rn] at *
              omega
            · have hk_lt : k < Rn := by
                by_contra! hge
                obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
                  (by simpa [Fintype.card_fin] using hge :
                    Fintype.card (Fin Rn) ≤ Fintype.card (Fin k))
                let B' := B.pullback e
                rcases isEdgeRamsey₂_iff.mp
                    (isEdgeRamsey₂_top_edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) B' with
                  h0 | h1
                · refine hB_free 0 (h0.trans ⟨⟨⟨e, fun {u v} huv ↦ ?_⟩, e.injective⟩⟩)
                  obtain ⟨hne, hb0⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
                  exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨e.injective.ne hne, hb0⟩
                · refine hB_free 1 (h1.trans ⟨⟨⟨e, fun {u v} huv ↦ ?_⟩, e.injective⟩⟩)
                  obtain ⟨hne, hb1⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
                  exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨e.injective.ne hne, hb1⟩
              have hR_le : R.card ≤ 4 * (Rn - 1) := by
                rw [← hX_sum]
                calc ∑ i : Fin k, (X i).card ≤ ∑ _i : Fin k, (n - 1) :=
                      Finset.sum_le_sum fun i _ ↦ hSmall i
                  _ = k * (n - 1) := by simp
                  _ ≤ (Rn - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
                  _ ≤ (Rn - 1) * 4 := Nat.mul_le_mul_left (Rn - 1) (by omega)
                  _ = 4 * (Rn - 1) := mul_comm _ _
              have hU_le : U.card ≤ m - 2 := by
                have : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨c₀, hc0S, c₁, hc1S, hc_ne⟩
                omega
              have hT_cap : ∑ d ∈ U, (T d).card ≤ zmmwyCap Rn (m - 2) := by
                have h1 : U.card * (n - 1) ≤ (m - 2) * (n - 1) :=
                  Nat.mul_le_mul_right (n - 1) hU_le
                exact (hT_sum.trans h1).trans
                  (mul_pred_le_zmmwyCap (n := n) (R := Rn) (by omega) (by omega) (by omega))
              have hR_cap : Rn - 1 ≤ zmmwyCap Rn (m - 2) := by
                rw [← zmmwyCap_two Rn]
                exact zmmwyCap_le_of_le le_rfl (m - 2) (by omega)
              rw [show m = (m - 2) + 2 by omega, zmmwyCap_add_two (by omega)]
              dsimp only [Rn] at *
              omega

/-- Theorem `\cite{ZMMWY}` (lines 138–141): exact $t$-color Gallai–Ramsey number of the book
graph $B_n$ for all $1 \le t$ and $2 \le n \le 5$. -/
theorem gallaiRamseyNumber_bookGraph_of_le_five (t n : ℕ) (ht : 1 ≤ t) (hn2 : 2 ≤ n)
    (hn5 : n ≤ 5) :
    gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) (bookGraph n) =
      if t = 1 then n + 2
      else if Even t then
        (edgeRamseyNumber₂ (bookGraph n) (bookGraph n) - 1) * 5 ^ ((t - 2) / 2) + 1
      else
        2 * (edgeRamseyNumber₂ (bookGraph n) (bookGraph n) - 1) * 5 ^ ((t - 3) / 2) + 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [gallaiRamseyNumber_one_top_fin_three]
    simp [Fintype.card_sum, add_comm]
  · have hne1 : t ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    let R := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
    have hR_lb : 4 * n + 1 ≤ R := four_mul_add_one_le_edgeRamseyNumber₂_bookGraph hn2 hn5
    have hcap_pos : 1 ≤ zmmwyCap R t := by
      have h2 := zmmwyCap_le_of_le (R := R) le_rfl t ht2
      rw [zmmwyCap_two] at h2
      omega
    have hcap : zmmwyCap R t + 1 =
        if Even t then (R - 1) * 5 ^ ((t - 2) / 2) + 1
        else 2 * (R - 1) * 5 ^ ((t - 3) / 2) + 1 := by
      rw [zmmwyCap_def]
      split_ifs <;> rfl
    rw [← hcap]
    apply le_antisymm
    · rw [gallaiRamseyNumber_le_iff (Nat.succ_pos _), isGallaiRamsey_top_fin_three_iff]
      intro C hC
      by_contra hno
      have hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c) := fun c hc ↦ hno ⟨c, hc⟩
      have hbound := upper_inv_gallai hn2 hn5 C hC hfree t t Finset.univ ∅ Finset.univ (fun _ ↦ ∅)
        (by simp) (by simp) ht2 (Finset.disjoint_empty_right Finset.univ) (by simp) (by simp)
        (fun _ _ _ _ _ ↦ by simp) (by simp)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_empty, add_zero] at hbound
      dsimp only [R] at hbound
      omega
    · have hlt : zmmwyCap R t <
          gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) (bookGraph n) := by
        rw [lt_gallaiRamseyNumber_iff hcap_pos, isGallaiRamsey_top_fin_three_iff]
        dsimp only [R]
        intro h
        obtain ⟨C, hC, hfree⟩ := exists_critical_gallaiColoring hn2 hn5 t ht2
        obtain ⟨c, hc⟩ := h C hC
        exact hfree c hc
      omega

end Papers.arxiv_2608_12673
