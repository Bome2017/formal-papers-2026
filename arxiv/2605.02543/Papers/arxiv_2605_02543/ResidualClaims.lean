module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Achintya Raya Polavarapu, "Proof of Thomassen's Conjecture on Highly connected subgraphs with
large chromatic number", arXiv:2605.02543 (v1), https://arxiv.org/abs/2605.02543v1. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_02543/README.md. -/

public import Papers.arxiv_2605_02543.NguyenReduction

import Mathlib.Tactic.Linarith

/-!
# Nguyen's Residual Claims 4.8 and 4.10

This module proves Nguyen's Claims 4.8 and 4.10 (Lemmas `\ref{lem:nguyen-claim48}` and
`\ref{lem:nguyen-claim410}` of Section 4 in `main.tex`) directly
on `ResidualReduction`.

## Main declarations

- `Papers.arxiv_2605_02543.ResidualReduction.claim48`: unconditional proof of Lemma
  `\ref{lem:nguyen-claim48}` (Nguyen's Claim 4.8).
- `Papers.arxiv_2605_02543.ResidualReduction.claim410`: unconditional proof of Lemma
  `\ref{lem:nguyen-claim410}` (Nguyen's Claim 4.10) when `χ ≤ |C| - 2k + 2` and `|C| ≥ 3k - 1`.

## Source correspondence

- `main.tex`:
  - Section 4, Lemma `\ref{lem:nguyen-claim48}`: `ResidualReduction.claim48`.
  - Section 4, Lemma `\ref{lem:nguyen-claim410}`: `ResidualReduction.claim410`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_02543

section ResidualClaims

/-- **Excess-weight lower bound on `I`**: for every `i ∈ R.I`,
`x_i ≥ t_i * (|C| - 3k + t' + s₁ + |S ∩ S_i| + q_i)`. -/
theorem ResidualReduction.claim48 {V C : Type*} [Fintype C]
    [DecidableEq V] [DecidableEq C] {H : SimpleGraph V} {k : ℕ}
    {T : Template H C} {χ : ℕ} {S : Fin χ → Finset V}
    (R : ResidualReduction H C k T χ S) {i : Fin χ} (hi : i ∈ R.I) :
    (R.x i : ℤ) ≥ (R.tVal i : ℤ) *
      ((Fintype.card C : ℤ) - 3 * k + R.t' + R.s1 + (T.S ∩ S i).card + R.qVal i) := by
  classical
  have hi_cases : i ∈ R.I0 ∨ i ∈ R.I1 := by
    rw [R.I_eq, Finset.mem_union] at hi
    exact hi
  rcases hi_cases with hi0 | hi1
  · have hi0' : i ∈ Finset.univ.filter (fun j ↦ R.tVal j = 0) := by
      rwa [← R.I0_eq]
    have hti : R.tVal i = 0 := (Finset.mem_filter.mp hi0').2
    rw [hti]
    simp
  · let rhs : ℤ := (Fintype.card C : ℤ) - 3 * k + R.t' + R.s1 + (T.S ∩ S i).card + R.qVal i
    by_cases hrhs : rhs ≤ 0
    · have hti_nonneg : (0 : ℤ) ≤ R.tVal i := Int.natCast_nonneg _
      have hmul_le : (R.tVal i : ℤ) * rhs ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hti_nonneg hrhs
      exact hmul_le.trans (Int.natCast_nonneg _)
    · push Not at hrhs
      have hi_not0 : i ∉ R.I0 := fun h0 ↦ (Finset.mem_sdiff.mp (R.I1_eq ▸ hi1)).2
        (Finset.mem_union_left _ h0)
      have hti_pos : 1 ≤ R.tVal i := by
        have hne : R.tVal i ≠ 0 := fun h0 ↦ hi_not0 (R.I0_eq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h0⟩)
        omega
      let usedS_out : Finset C :=
        (T.S.attach.filter (fun s ↦ s.1 ∉ S i)).image (fun s ↦ T.c s)
      let c2_out : Finset C :=
        usedS_out ∪ (Finset.univ.erase i).biUnion R.usedP' ∪ R.used2
      have hc2_out_mem : ∀ w (hw2 : w ∈ R.S2), w ∉ S i → R.c2 ⟨w, hw2⟩ ∈ c2_out := by
        intro w hw2 hw_notSi
        have hw2' : w ∈ R.S1 ∪ R.I2.biUnion R.X := R.S2_eq ▸ hw2
        rcases Finset.mem_union.mp hw2' with hw1 | hwX
        · rw [R.c2_ext w hw1 hw2]
          have hw1' : w ∈ T.S ∪ Finset.univ.biUnion R.P' := R.S1_eq ▸ hw1
          rcases Finset.mem_union.mp hw1' with hwS | hwP'
          · rw [R.c1_S w hwS hw1]
            refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
            refine Finset.mem_image.mpr ⟨⟨w, hwS⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_attach _ _, hw_notSi⟩, rfl⟩
          · rcases Finset.mem_biUnion.mp hwP' with ⟨j, -, hwP'j⟩
            have hji : j ≠ i := fun heq ↦
              hw_notSi (heq ▸ (Finset.mem_sdiff.mp (R.P_eq j ▸ R.P'_sub j hwP'j)).1)
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
              R.c1_P'_mem j w hwP'j hw1⟩
        · rcases Finset.mem_biUnion.mp hwX with ⟨j, hj2, hwXj⟩
          exact Finset.mem_union_right _ (R.c2_X_mem j hj2 w hwXj hw2)
      have hc2_out_card : c2_out.card + (T.S ∩ S i).card + R.qVal i + R.s1 ≤
          T.S.card + R.p := by
        have hcard_un : c2_out.card ≤
            usedS_out.card + ((Finset.univ.erase i).biUnion R.usedP').card + R.used2.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h1_le : usedS_out.card + (T.S ∩ S i).card ≤ T.S.card := by
          have hcard_flt : (T.S.attach.filter (fun s ↦ s.1 ∉ S i)).card =
              T.S.card - (T.S ∩ S i).card := by
            have hbij : (T.S.attach.filter (fun s ↦ s.1 ∉ S i)).card = (T.S \ S i).card := by
              refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
              · intro x hx
                exact Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
              · intro x _ y _ hxy; exact Subtype.ext hxy
              · intro u hu
                rcases Finset.mem_sdiff.mp hu with ⟨huS, hu_not⟩
                exact ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu_not⟩, rfl⟩
            have h1 : (T.S \ S i).card + (T.S ∩ S i).card = T.S.card :=
              Finset.card_sdiff_add_card_inter T.S (S i)
            omega
          have hSi_le : (T.S ∩ S i).card ≤ T.S.card :=
            Finset.card_le_card Finset.inter_subset_left
          have him := Finset.card_image_le (f := fun s : T.S ↦ T.c s)
            (s := T.S.attach.filter (fun s ↦ s.1 ∉ S i))
          change usedS_out.card ≤ (T.S.attach.filter (fun s ↦ s.1 ∉ S i)).card at him
          omega
        have h2_le : ((Finset.univ.erase i).biUnion R.usedP').card ≤
            ∑ j ∈ Finset.univ.erase i, R.qVal j :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ ↦ R.usedP'_card j)
        have h3_le : R.used2.card ≤ ∑ j ∈ R.I2, R.tVal j := R.used2_card
        have hsum_q_eq : (∑ j ∈ Finset.univ.erase i, R.qVal j) + R.qVal i =
            ∑ j : Fin χ, R.qVal j := by
          rw [Nat.add_comm]
          exact Finset.add_sum_erase Finset.univ R.qVal (Finset.mem_univ i)
        have hI12_disj : Disjoint R.I1 R.I2 := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_sdiff.mp (R.I1_eq ▸ hj1)).2 (Finset.mem_union_right _ hj2)
        have hsum_t_eq : (∑ j ∈ R.I2, R.tVal j) + R.s1 = ∑ j : Fin χ, R.tVal j := by
          rw [R.s1_eq, Nat.add_comm, ← Finset.sum_union hI12_disj]
          have hsub : R.I1 ∪ R.I2 ⊆ Finset.univ := Finset.subset_univ _
          have hzero : ∑ j ∈ Finset.univ \ (R.I1 ∪ R.I2), R.tVal j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj0 : j ∈ R.I0 := by
              rw [Finset.mem_sdiff, Finset.mem_union] at hj
              by_contra hj_not0
              apply hj.2
              by_cases hj2 : j ∈ R.I2
              · exact Or.inr hj2
              · exact Or.inl (R.I1_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  simp only [Finset.mem_union, not_or]; exact ⟨hj_not0, hj2⟩⟩)
            have hj0' : j ∈ Finset.univ.filter (fun j ↦ R.tVal j = 0) := by
              rwa [← R.I0_eq]
            exact (Finset.mem_filter.mp hj0').2
          rw [← Finset.sum_sdiff hsub, hzero, Nat.zero_add]
        have hsum_qt : (∑ j : Fin χ, R.qVal j) + ∑ j : Fin χ, R.tVal j = R.p := by
          rw [R.p_eq, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ R.q_add_t j
        omega
      let Cstar : Finset C := Finset.univ \ c2_out
      have hCstar_card : Cstar.card = Fintype.card C - c2_out.card := by
        rw [← Finset.card_univ]
        exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
      have hSpt' := R.S_add_p_add_t'
      have hCstar_int : (Cstar.card : ℤ) ≥ rhs + k := by
        have hC_ge : c2_out.card ≤ Fintype.card C := Finset.card_le_univ _
        have hCstar_z : (Cstar.card : ℤ) = (Fintype.card C : ℤ) - c2_out.card := by omega
        have hc2_z : (c2_out.card : ℤ) + (T.S ∩ S i).card + R.qVal i + R.s1 ≤
            T.S.card + R.p := by exact_mod_cast hc2_out_card
        have hSpt'_z : (T.S.card : ℤ) + R.p + R.t' = 2 * k := by exact_mod_cast hSpt'
        dsimp only [rhs]
        omega
      have hk_le_Cstar : k ≤ Cstar.card := by
        have hrhs1 : (1 : ℤ) ≤ rhs := by omega
        omega
      by_contra hlt
      push Not at hlt
      have hx_lt_nat : R.x i + R.tVal i * k < R.tVal i * Cstar.card := by
        have hx_z : (R.x i : ℤ) < (R.tVal i : ℤ) * rhs := hlt
        have h1 : (R.tVal i : ℤ) * (rhs + k) ≤ (R.tVal i : ℤ) * Cstar.card :=
          mul_le_mul_of_nonneg_left hCstar_int (Int.natCast_nonneg _)
        have h2 : (R.x i : ℤ) + (R.tVal i : ℤ) * k < (R.tVal i : ℤ) * Cstar.card := by
          linarith
        exact_mod_cast h2
      have hX_lt : T.forbiddenWeight (R.X i) < R.tVal i * Cstar.card := by
        rw [R.x_spec i]
        exact hx_lt_nat
      have hX_eq_parts : R.X i =
          (Finset.univ : Finset (Fin (R.tVal i + 1))).biUnion (R.parts i) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨R.parts_cover i v, fun ⟨j, hj⟩ ↦ R.parts_sub i j hj⟩
      have hX_disj_S : Disjoint (R.X i) T.S := by
        have hsub : R.X i ⊆ S i \ T.S := (R.X_eq i) ▸ (R.P_eq i ▸ Finset.sdiff_subset)
        exact Finset.disjoint_left.mpr fun v hv hS ↦ (Finset.mem_sdiff.mp (hsub hv)).2 hS
      have hsum_parts : ∑ j : Fin (R.tVal i + 1), ∑ v ∈ R.parts i j, (T.F v).card <
          (R.tVal i + 1 - 1) * Cstar.card := by
        have hsum_eq : ∑ j : Fin (R.tVal i + 1), ∑ v ∈ R.parts i j, (T.F v).card =
            T.forbiddenWeight (R.X i) := by
          rw [Template.forbiddenWeight_eq_sum_of_disjoint T hX_disj_S, hX_eq_parts]
          exact (Finset.sum_biUnion (fun a _ b _ hab ↦ R.parts_disjoint i hab)).symm
        rw [hsum_eq, Nat.add_sub_cancel]
        exact hX_lt
      have hm2 : 2 ≤ R.tVal i + 1 := by omega
      obtain ⟨α, a, b, hαC, hab, hα_a, hα_b⟩ :=
        pigeonhole_two_parts_avoid_color hm2 T.F (R.parts i) Cstar hsum_parts
      let idx := (Finset.univ : Finset (Fin (R.tVal i + 1)))
      have hpart_avail : ∀ j : Fin (R.tVal i + 1), ∃ β ∈ Cstar, ∀ v ∈ R.parts i j, β ∉ T.F v :=
        fun j ↦ by
          by_cases hja : j = a
          · exact ⟨α, hαC, fun v hv ↦ hα_a v (hja ▸ hv)⟩
          · by_cases hjb : j = b
            · exact ⟨α, hαC, fun v hv ↦ hα_b v (hjb ▸ hv)⟩
            · have hlight : T.forbiddenWeight (R.parts i j) < k := R.parts_light i j
              have hdisj_j : Disjoint (R.parts i j) T.S :=
                hX_disj_S.mono_left (R.parts_sub i j)
              have hbi_lt : ((R.parts i j).biUnion T.F).card < Cstar.card := by
                rw [Template.forbiddenWeight_eq_sum_of_disjoint T hdisj_j] at hlight
                calc
                  ((R.parts i j).biUnion T.F).card ≤ ∑ v ∈ R.parts i j, (T.F v).card :=
                    Finset.card_biUnion_le
                  _ < k := hlight
                  _ ≤ Cstar.card := hk_le_Cstar
              by_contra hnone
              push Not at hnone
              have hsubC : Cstar ⊆ (R.parts i j).biUnion T.F := fun β hβ ↦ by
                rcases hnone β hβ with ⟨v, hv, hFv⟩
                exact Finset.mem_biUnion.mpr ⟨v, hv, hFv⟩
              exact hbi_lt.not_ge (Finset.card_le_card hsubC)
      let rawCol : Fin (R.tVal i + 1) → C := fun j ↦
        if j = a ∨ j = b then α else (hpart_avail j).choose
      have hraw_mem : ∀ j, rawCol j ∈ Cstar := fun j ↦ by
        dsimp only [rawCol]
        split_ifs
        · exact hαC
        · exact (hpart_avail j).choose_spec.1
      have hraw_av : ∀ j, ∀ v ∈ R.parts i j, rawCol j ∉ T.F v := fun j v hv ↦ by
        dsimp only [rawCol]
        split_ifs with hj
        · rcases hj with rfl | rfl
          · exact hα_a v hv
          · exact hα_b v hv
        · exact (hpart_avail j).choose_spec.2 v hv
      let D : Finset C := insert α ((idx.erase a |>.erase b).image rawCol)
      have hD_card : D.card ≤ R.tVal i := by
        have hsub : (idx.erase a |>.erase b).card = R.tVal i - 1 := by
          have hb_mem : b ∈ idx.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hb_mem,
            Finset.card_erase_of_mem (Finset.mem_univ a)]
          simp
        calc
          D.card ≤ ((idx.erase a |>.erase b).image rawCol).card + 1 := Finset.card_insert_le _ _
          _ ≤ (idx.erase a |>.erase b).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = R.tVal i - 1 + 1 := by rw [hsub]
          _ = R.tVal i := Nat.sub_add_cancel hti_pos
      have hD_sub : D ⊆ Cstar := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcm
        · exact hαC
        · rcases Finset.mem_image.mp hcm with ⟨j, -, rfl⟩
          exact hraw_mem j
      have hX_cov : ∀ v ∈ R.X i, ∃! j : Fin (R.tVal i + 1), v ∈ R.parts i j := fun v hv ↦ by
        obtain ⟨j, hj⟩ := R.parts_cover i v hv
        refine ⟨j, hj, fun j' hj' ↦ ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (R.parts_disjoint i hne) hj' hj
      let f : V → C := fun v ↦
        if hv : v ∈ R.X i then rawCol (hX_cov v hv).choose else α
      refine R.I2_greedy i hi1 D f hD_card fun v hv ↦ ?_
      let j := (hX_cov v hv).choose
      have hvj : v ∈ R.parts i j := (hX_cov v hv).choose_spec.1
      have hf_eq : f v = rawCol j := by simp [f, hv, j]
      have hf_in_D : f v ∈ D := by
        rw [hf_eq]
        by_cases hja : j = a
        · simp [rawCol, hja, D]
        · by_cases hjb : j = b
          · simp [rawCol, hjb, D]
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨j, Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ _⟩⟩, rfl⟩)
      have hf_Cstar : f v ∈ Cstar := hD_sub hf_in_D
      have hf_not_out : f v ∉ c2_out := (Finset.mem_sdiff.mp hf_Cstar).2
      refine ⟨hf_in_D, hf_eq ▸ hraw_av j v hvj, fun w hw2 hw_notSi heq ↦ ?_⟩
      exact hf_not_out (heq ▸ hc2_out_mem w hw2 hw_notSi)

/-- **Large residual color lists outside a bounded subset**: under `k ≥ 1` and `|C| ≥ 3k - 1`,
if `χ ≤ |C| - 2k + 2`, then there exists `J ⊆ R.I` with `R.I1 ⊆ J`, `|J| ≤ |C| - 2k + 1`, and
`|R.L i| ≥ |R.I|` for all `i ∈ R.I \ J`. -/
theorem ResidualReduction.claim410 {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    {H : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {T : Template H C} {χ : ℕ}
    {S : Fin χ → Finset V} (R : ResidualReduction H C k T χ S)
    (hχ : χ ≤ Fintype.card C - 2 * k + 2) (hC : 3 * k - 1 ≤ Fintype.card C) :
    ∃ J : Finset (Fin χ), J ⊆ R.I ∧ R.I1 ⊆ J ∧ J.card ≤ Fintype.card C - 2 * k + 1 ∧
      ∀ i ∈ R.I \ J, R.I.card ≤ (R.L i).card := by
  classical
  by_cases hI_le : R.I.card ≤ Fintype.card C - 2 * k + 1
  · exact ⟨R.I, Finset.Subset.rfl, by rw [R.I_eq]; exact Finset.subset_union_right,
      hI_le, fun _ hi ↦ absurd hi (by simp)⟩
  · have hI_ge : Fintype.card C - 2 * k + 2 ≤ R.I.card := by omega
    have hI_le_χ : R.I.card ≤ χ := (Finset.card_le_univ R.I).trans_eq (Fintype.card_fin χ)
    have hI_eq_card : R.I.card = Fintype.card C - 2 * k + 2 := by omega
    have hχ_eq : χ = Fintype.card C - 2 * k + 2 := by omega
    have hI_univ : R.I = Finset.univ :=
      Finset.eq_univ_of_card R.I (by simpa [Fintype.card_fin] using hI_eq_card.trans hχ_eq.symm)
    have hex : ∃ i ∈ R.I0, R.I.card ≤ (R.L i).card := by
      by_contra hnone
      push Not at hnone
      have hL_lt : ∀ i ∈ R.I0, (R.L i).card ≤ Fintype.card C - 2 * k + 1 := fun i hi0 ↦ by
        have hlt := hnone i hi0
        omega
      have hL_ge : ∀ i ∈ R.I,
          Fintype.card C - (2 * k - R.t' - (T.S ∩ S i).card - R.pVal i) - R.y i ≤
            (R.L i).card := fun i hiI ↦ by
        rw [R.L_eq]
        have hbi : ((R.Y i).biUnion T.F).card ≤ R.y i := by
          rw [R.y_eq]
          have hdisj : Disjoint (R.Y i) T.S := by
            have hsub := R.Y_sub_P i
            rw [R.P_eq i] at hsub
            exact Finset.disjoint_left.mpr fun v hv hS ↦ (Finset.mem_sdiff.mp (hsub hv)).2 hS
          rw [Template.forbiddenWeight_eq_sum_of_disjoint T hdisj]
          exact Finset.card_biUnion_le
        have hcard_sdiff : (R.L i).card =
            Fintype.card C - (R.c3UsedOutside i ∪ (R.Y i).biUnion T.F).card := by
          rw [R.L_eq, ← Finset.card_univ]
          exact Finset.card_sdiff_of_subset (Finset.subset_univ _)
        have hcard_un : (R.c3UsedOutside i ∪ (R.Y i).biUnion T.F).card ≤
            (R.c3UsedOutside i).card + ((R.Y i).biUnion T.F).card :=
          Finset.card_union_le _ _
        have hcout := R.c3UsedOutside_card i hiI
        rw [R.L_eq] at hcard_sdiff
        omega
      have hx_I0 : ∀ i ∈ R.I0,
          (R.t' : ℤ) - 1 + (T.S ∩ S i).card + R.qVal i ≤ R.x i := fun i hi0 ↦ by
        have hiI : i ∈ R.I := R.I_eq ▸ Finset.mem_union_left _ hi0
        have hi0' : i ∈ Finset.univ.filter (fun j ↦ R.tVal j = 0) := by
          rwa [← R.I0_eq]
        have hti : R.tVal i = 0 := (Finset.mem_filter.mp hi0').2
        have hpi : R.pVal i = R.qVal i := by
          have h := R.q_add_t i
          omega
        have hL1 := hL_ge i hiI
        have hL2 := hL_lt i hi0
        have hx_eq := R.x_eq_y_I0 i hi0
        have hSi_le : (T.S ∩ S i).card ≤ T.S.card := Finset.card_le_card Finset.inter_subset_left
        have hpi_le : R.pVal i ≤ R.p := by
          rw [R.p_eq]
          exact Finset.single_le_sum (f := R.pVal) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hSpt' := R.S_add_p_add_t'
        have hle_2k : (T.S ∩ S i).card + R.pVal i ≤ 2 * k - R.t' := by omega
        have h2k_ge : 2 * k - R.t' - (T.S ∩ S i).card - R.pVal i + R.y i ≤
            Fintype.card C := by
          have hy_lt : R.y i < k := R.y_lt i hiI
          have ht'_pos : 1 ≤ R.t' := R.t'_pos
          omega
        have hn_sub : (Fintype.card C - (2 * k - R.t' - (T.S ∩ S i).card - R.pVal i) -
            R.y i : ℕ) ≤ Fintype.card C - 2 * k + 1 := le_trans hL1 hL2
        have hnat : R.t' + (T.S ∩ S i).card + R.qVal i ≤ R.x i + 1 := by omega
        omega
      have hC_int : (3 * k - 1 : ℤ) ≤ Fintype.card C := by
        have h3k1 : 1 ≤ 3 * k := by omega
        have hz : ((3 * k - 1 : ℕ) : ℤ) ≤ Fintype.card C := Int.ofNat_le.mpr hC
        rwa [Int.ofNat_sub h3k1] at hz
      have hx_I1 : ∀ i ∈ R.I1,
          (R.tVal i : ℤ) * (R.t' + R.s1 - 1) + (T.S ∩ S i).card + R.qVal i ≤ R.x i :=
        fun i hi1 ↦ by
          have hiI : i ∈ R.I := R.I_eq ▸ Finset.mem_union_right _ hi1
          have h48 := R.claim48 hiI
          have hi_not0 : i ∉ R.I0 := fun h0 ↦
            (Finset.mem_sdiff.mp (R.I1_eq ▸ hi1)).2 (Finset.mem_union_left _ h0)
          have hti_pos : 1 ≤ R.tVal i := by
            have hne : R.tVal i ≠ 0 := fun h0 ↦
              hi_not0 (R.I0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
            omega
          have hti_z : (1 : ℤ) ≤ R.tVal i := by exact_mod_cast hti_pos
          have hti_nn : (0 : ℤ) ≤ R.tVal i := Int.natCast_nonneg _
          have hsq_nn : (0 : ℤ) ≤ ((T.S ∩ S i).card : ℤ) + R.qVal i := by positivity
          have hmul_sq : ((T.S ∩ S i).card : ℤ) + R.qVal i ≤
              (R.tVal i : ℤ) * (((T.S ∩ S i).card : ℤ) + R.qVal i) := by
            nlinarith
          have hle_rhs : (R.t' : ℤ) + R.s1 + (T.S ∩ S i).card + R.qVal i - 1 ≤
              (Fintype.card C : ℤ) - 3 * k + R.t' + R.s1 + (T.S ∩ S i).card + R.qVal i := by
            linarith
          have hstep := (mul_le_mul_of_nonneg_left hle_rhs hti_nn).trans h48
          linarith
      have hI01_disj : Disjoint R.I0 R.I1 := Finset.disjoint_left.mpr fun j hj0 hj1 ↦
        (Finset.mem_sdiff.mp (R.I1_eq ▸ hj1)).2 (Finset.mem_union_left _ hj0)
      have hI01_univ : R.I0 ∪ R.I1 = Finset.univ := by rw [← R.I_eq, hI_univ]
      have hsum_Si : (∑ i ∈ R.I0, (T.S ∩ S i).card) + ∑ i ∈ R.I1, (T.S ∩ S i).card = T.S.card := by
        rw [← Finset.sum_union hI01_disj, hI01_univ]
        have hdisj_S : Pairwise fun i j ↦ Disjoint (T.S ∩ S i) (T.S ∩ S j) := fun i j hij ↦
          (R.S_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
        have hunion_S : T.S = (Finset.univ : Finset (Fin χ)).biUnion (fun i ↦ T.S ∩ S i) := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          exact ⟨fun hvS ↦ let ⟨i, hi⟩ := R.S_cov v; ⟨i, hvS, hi⟩, fun ⟨_, hvS, _⟩ ↦ hvS⟩
        conv_rhs => rw [hunion_S]
        exact (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_S hij)).symm
      have hsum_q : (∑ i ∈ R.I0, R.qVal i) + ∑ i ∈ R.I1, R.qVal i + R.s1 = R.p := by
        rw [R.p_eq, R.s1_eq, ← Finset.sum_union hI01_disj, hI01_univ]
        have hzero : ∑ i ∈ R.I0, R.tVal i = 0 := by
          refine Finset.sum_eq_zero fun i hi0 ↦ ?_
          have hi0' : i ∈ Finset.univ.filter (fun j ↦ R.tVal j = 0) := by
            rwa [← R.I0_eq]
          exact (Finset.mem_filter.mp hi0').2
        calc
          (∑ i : Fin χ, R.qVal i) + ∑ i ∈ R.I1, R.tVal i
              = (∑ i : Fin χ, R.qVal i) + (∑ i ∈ R.I0, R.tVal i + ∑ i ∈ R.I1, R.tVal i) := by
                rw [hzero, Nat.zero_add]
          _ = (∑ i : Fin χ, R.qVal i) + ∑ i : Fin χ, R.tVal i := by
                rw [← Finset.sum_union hI01_disj, hI01_univ]
          _ = ∑ i : Fin χ, R.pVal i := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ R.q_add_t i
      have hI0_plus_s1 : k + 1 ≤ R.I0.card + R.s1 := by
        have hI1_le_s1 : R.I1.card ≤ R.s1 := by
          rw [R.s1_eq]
          have h1 : ∀ i ∈ R.I1, 1 ≤ R.tVal i := fun i hi1 ↦ by
            have hi_not0 : i ∉ R.I0 := fun h0 ↦
              (Finset.mem_sdiff.mp (R.I1_eq ▸ hi1)).2 (Finset.mem_union_left _ h0)
            have hne : R.tVal i ≠ 0 := fun h0 ↦
              hi_not0 (R.I0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
            omega
          calc
            R.I1.card = ∑ _i ∈ R.I1, 1 := by simp
            _ ≤ ∑ i ∈ R.I1, R.tVal i := Finset.sum_le_sum h1
        have hcard_un : R.I0.card + R.I1.card = R.I.card := by
          rw [R.I_eq, Finset.card_union_of_disjoint hI01_disj]
        omega
      have hsum_I0_z : (R.I0.card : ℤ) * (R.t' - 1) +
          ∑ i ∈ R.I0, ((T.S ∩ S i).card : ℤ) + ∑ i ∈ R.I0, (R.qVal i : ℤ) ≤
          ∑ i ∈ R.I0, (R.x i : ℤ) := by
        have hsum1 : ∑ i ∈ R.I0, ((R.t' : ℤ) - 1 + (T.S ∩ S i).card + R.qVal i) ≤
            ∑ i ∈ R.I0, (R.x i : ℤ) :=
          Finset.sum_le_sum fun i hi ↦ hx_I0 i hi
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
        linarith
      have hsum_I1_z : (R.s1 : ℤ) * (R.t' + R.s1 - 1) +
          ∑ i ∈ R.I1, ((T.S ∩ S i).card : ℤ) + ∑ i ∈ R.I1, (R.qVal i : ℤ) ≤
          ∑ i ∈ R.I1, (R.x i : ℤ) := by
        have hsum1 : ∑ i ∈ R.I1,
            ((R.tVal i : ℤ) * (R.t' + R.s1 - 1) + (T.S ∩ S i).card + R.qVal i) ≤
            ∑ i ∈ R.I1, (R.x i : ℤ) :=
          Finset.sum_le_sum fun i hi ↦ hx_I1 i hi
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum1
        have hs1_cast : ∑ i ∈ R.I1, (R.tVal i : ℤ) = (R.s1 : ℤ) := by
          rw [R.s1_eq, Nat.cast_sum]
        rw [hs1_cast] at hsum1
        exact hsum1
      have hsum_x_z : ∑ i ∈ R.I0, (R.x i : ℤ) + ∑ i ∈ R.I1, (R.x i : ℤ) =
          ∑ i : Fin χ, (R.x i : ℤ) := by
        rw [← Finset.sum_union hI01_disj, hI01_univ]
      have hsum_x_lt_z : (∑ i : Fin χ, (R.x i : ℤ)) < k * R.t' := by
        exact_mod_cast R.sum_x_lt
      have hSpt'_z : (T.S.card : ℤ) + R.p + R.t' = 2 * k := by exact_mod_cast R.S_add_p_add_t'
      have hSi_z : ∑ i ∈ R.I0, ((T.S ∩ S i).card : ℤ) + ∑ i ∈ R.I1, ((T.S ∩ S i).card : ℤ) =
          T.S.card := by exact_mod_cast hsum_Si
      have hq_z : ∑ i ∈ R.I0, (R.qVal i : ℤ) + ∑ i ∈ R.I1, (R.qVal i : ℤ) + R.s1 = R.p := by
        exact_mod_cast hsum_q
      have ht'_1 : (1 : ℤ) ≤ R.t' := by exact_mod_cast R.t'_pos
      have hs1_nn : (0 : ℤ) ≤ R.s1 := Int.natCast_nonneg _
      have hI0s1_z : (k : ℤ) + 1 ≤ R.I0.card + R.s1 := by exact_mod_cast hI0_plus_s1
      have hs1_sq : (0 : ℤ) ≤ (R.s1 : ℤ) * (R.s1 - 1) := by
        rcases eq_or_lt_of_le hs1_nn with h0 | hpos
        · rw [← h0]; simp
        · exact mul_nonneg hs1_nn (by linarith)
      have hterm1 : (k + 1 : ℤ) * (R.t' - 1) ≤ (R.I0.card + R.s1 : ℤ) * (R.t' - 1) :=
        mul_le_mul_of_nonneg_right hI0s1_z (by linarith)
      have hcomb : (R.I0.card + R.s1 : ℤ) * (R.t' - 1) + (R.s1 : ℤ) * R.s1 +
          (T.S.card + R.p - R.s1) ≤ ∑ i : Fin χ, (R.x i : ℤ) := by
        linarith
      have hfinal : (k : ℤ) * R.t' + (R.t' - 1) ≤ ∑ i : Fin χ, (R.x i : ℤ) := by
        nlinarith [ht'_1, hs1_nn, hSpt'_z, hterm1, hcomb]
      linarith
    obtain ⟨i₀, hi₀_I0, hi₀_L⟩ := hex
    refine ⟨R.I.erase i₀, Finset.erase_subset _ _, ?_, ?_, fun i hi ↦ ?_⟩
    · intro i hi1
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, R.I_eq ▸ Finset.mem_union_right _ hi1⟩
      rw [heq] at hi1
      exact (Finset.mem_sdiff.mp (R.I1_eq ▸ hi1)).2 (Finset.mem_union_left _ hi₀_I0)
    · have hi₀_I : i₀ ∈ R.I := R.I_eq ▸ Finset.mem_union_left _ hi₀_I0
      rw [Finset.card_erase_of_mem hi₀_I, hI_eq_card]
      omega
    · have hi_mem : i ∈ R.I := (Finset.mem_sdiff.mp hi).1
      have hi_not_er : i ∉ R.I.erase i₀ := (Finset.mem_sdiff.mp hi).2
      have hi_eq : i = i₀ := by
        by_contra hne
        exact hi_not_er (Finset.mem_erase.mpr ⟨hne, hi_mem⟩)
      exact hi_eq ▸ hi₀_L

end ResidualClaims

end Papers.arxiv_2605_02543
