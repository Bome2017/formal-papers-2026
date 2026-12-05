module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Wu, Stefan Grünewald, "On the maximum
   size of 2-weakly compatible split systems", arXiv:2608.23275,
   https://arxiv.org/abs/2608.23275. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23275.HardPartners

/-!
# Partner Uniqueness for Hard 6-Vertices

This module formalizes Lemma 2(iii) from Section 3 of Wu and
Grünewald (`arXiv:2608.23275v1`) under standard Lean axioms:

* `Papers.arxiv_2608_23275.eq_of_isPartner_of_four_le_card`: no vertex `A` with `4 ≤ #A` is a
  partner of two distinct hard 6-vertices.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, Lemma 2(iii) (, L173–194):
  `eq_of_isPartner_of_four_le_card` (under the sharp cardinality hypothesis `4 ≤ #A`).
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section PartnerUniqueness

private lemma nodup_six {α : Type*} {z₁ z₂ z₃ z₄ z₅ z₆ : α}
    (h1 : z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₁ ≠ z₄ ∧ z₁ ≠ z₅ ∧ z₁ ≠ z₆)
    (h2 : z₂ ≠ z₃ ∧ z₂ ≠ z₄ ∧ z₂ ≠ z₅ ∧ z₂ ≠ z₆)
    (h3 : z₃ ≠ z₄ ∧ z₃ ≠ z₅ ∧ z₃ ≠ z₆)
    (h4 : z₄ ≠ z₅ ∧ z₄ ≠ z₆) (h5 : z₅ ≠ z₆) :
    [z₁, z₂, z₃, z₄, z₅, z₆].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨h1, h2, h3, h4, h5⟩

variable {α : Type*} [DecidableEq α]

private lemma notMem_insert_erase_of_ne {x y b : α} {A : Finset α}
    (hxy : x ≠ y) (hx : x ∉ A) : x ∉ insert y (A.erase b) :=
  fun h ↦ (mem_insert.mp h).elim hxy fun h' ↦ hx (mem_of_mem_erase h')

private lemma notMem_insert2_erase {x z y b : α} {A : Finset α}
    (hxz : x ≠ z) (hxy : x ≠ y) (hx : x ∉ A) : x ∉ insert z (insert y (A.erase b)) :=
  fun h ↦ (mem_insert.mp h).elim hxz (notMem_insert_erase_of_ne hxy hx)

private lemma notMem_insert2_erase_self {z y b : α} {A : Finset α}
    (hbz : b ≠ z) (hby : b ≠ y) : b ∉ insert z (insert y (A.erase b)) :=
  fun h ↦ (mem_insert.mp h).elim hbz fun h' ↦
    (mem_insert.mp h').elim hby (notMem_erase b A)

private lemma isPartner_back_data {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A₁ A : Finset α} (hp : IsPartner r S A₁ A) :
    ∃ a₁ ∈ X.erase r \ A, ∃ b₁ ∈ A,
      A₁ = insert a₁ (A.erase b₁) ∧
      insert a₁ A ∈ splitVertexSet r S ∧
      A.erase b₁ ∈ splitVertexSet r S ∧
      outDeg r S (A.erase b₁) = 2 ∧
      inDeg r S (insert a₁ A) = 2 ∧
      ∃ c₁ c₂ d₁ d₂ : α,
        c₁ ∈ X.erase r \ A ∧ c₂ ∈ X.erase r \ A ∧ c₁ ≠ a₁ ∧ c₂ ≠ a₁ ∧ c₁ ≠ c₂ ∧
        insert c₁ A₁ ∈ splitVertexSet r S ∧ insert c₂ A₁ ∈ splitVertexSet r S ∧
        d₁ ∈ A ∧ d₂ ∈ A ∧ d₁ ≠ b₁ ∧ d₂ ≠ b₁ ∧ d₁ ≠ d₂ ∧
        A₁.erase d₁ ∈ splitVertexSet r S ∧ A₁.erase d₂ ∈ splitVertexSet r S := by
  have hA₁mem : A₁ ∈ splitVertexSet r S := hp.isHardSixVertex.mem_splitVertexSet
  rcases hp.exists_witness with ⟨a₁, d₁, d₂, b₁, c₁, c₂, hnda, hndb, hin, hout, hEq, _⟩
  have ha₁f := mem_filter.mp (hin ▸ (by simp : a₁ ∈ ({a₁, d₁, d₂} : Finset α)))
  have hd₁f := mem_filter.mp (hin ▸ (by simp : d₁ ∈ ({a₁, d₁, d₂} : Finset α)))
  have hd₂f := mem_filter.mp (hin ▸ (by simp : d₂ ∈ ({a₁, d₁, d₂} : Finset α)))
  have hb₁f := mem_filter.mp (hout ▸ (by simp : b₁ ∈ ({b₁, c₁, c₂} : Finset α)))
  have hc₁f := mem_filter.mp (hout ▸ (by simp : c₁ ∈ ({b₁, c₁, c₂} : Finset α)))
  have hc₂f := mem_filter.mp (hout ▸ (by simp : c₂ ∈ ({b₁, c₁, c₂} : Finset α)))
  have hb₁s := mem_sdiff.mp hb₁f.1
  have hc₁s := mem_sdiff.mp hc₁f.1
  have hc₂s := mem_sdiff.mp hc₂f.1
  rcases nodup_triple_iff.mp hnda with ⟨⟨had1, had2⟩, hd12⟩
  rcases nodup_triple_iff.mp hndb with ⟨⟨hbc1, hbc2⟩, hc12⟩
  have hA₁er : A₁ ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hA₁mem
  have ha₁_notA : a₁ ∉ A := by
    rw [hEq]
    intro h
    rcases mem_insert.mp h with rfl | h'
    · exact hb₁s.2 ha₁f.1
    · exact (mem_erase.mp h').1 rfl
  have hb₁_A : b₁ ∈ A := hEq ▸ mem_insert_self b₁ (A₁.erase a₁)
  have hback : A₁ = insert a₁ (A.erase b₁) := by
    rw [hEq, erase_insert (fun h ↦ hb₁s.2 (mem_of_mem_erase h)), insert_erase ha₁f.1]
  have hins_eq : insert a₁ A = insert b₁ A₁ := by
    rw [hEq, insert_comm, insert_erase ha₁f.1]
  have her_eq : A.erase b₁ = A₁.erase a₁ := by
    rw [hEq, erase_insert (fun h ↦ hb₁s.2 (mem_of_mem_erase h))]
  have hc_notA : ∀ c : α, c ∉ A₁ → c ≠ b₁ → c ∉ A := by
    intro c hc1 hcb hcA
    rw [hEq] at hcA
    rcases mem_insert.mp hcA with rfl | h'
    · exact hcb rfl
    · exact hc1 (mem_of_mem_erase h')
  have hd_A : ∀ d : α, d ∈ A₁ → d ≠ a₁ → d ∈ A := by
    intro d hd1 hda
    rw [hEq]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hda, hd1⟩)
  have hca₁ : ∀ c : α, c ∉ A₁ → c ≠ a₁ := fun c hc1 h ↦ hc1 (h ▸ ha₁f.1)
  have hdb₁ : ∀ d : α, d ∈ A₁ → d ≠ b₁ := fun d hd1 h ↦ hb₁s.2 (h ▸ hd1)
  refine ⟨a₁, mem_sdiff.mpr ⟨hA₁er ha₁f.1, ha₁_notA⟩, b₁, hb₁_A, hback,
    hins_eq ▸ hb₁f.2, her_eq ▸ ha₁f.2,
    her_eq ▸ outDeg_erase_eq_two_of_isPartner hr hS hp ha₁f.1 hb₁s.2 hEq,
    hins_eq ▸ inDeg_insert_eq_two_of_isPartner hr hS hp ha₁f.1 hb₁s.2 hEq,
    c₁, c₂, d₁, d₂,
    mem_sdiff.mpr ⟨hc₁s.1, hc_notA c₁ hc₁s.2 (Ne.symm hbc1)⟩,
    mem_sdiff.mpr ⟨hc₂s.1, hc_notA c₂ hc₂s.2 (Ne.symm hbc2)⟩,
    hca₁ c₁ hc₁s.2, hca₁ c₂ hc₂s.2, hc12, hc₁f.2, hc₂f.2,
    hd_A d₁ hd₁f.1 (Ne.symm had1), hd_A d₂ hd₂f.1 (Ne.symm had2),
    hdb₁ d₁ hd₁f.1, hdb₁ d₂ hd₂f.1, hd12, hd₁f.2, hd₂f.2⟩

private lemma ne_of_isPartner_back {X : Finset α} {r : α} (hr : r ∈ X) {S : SplitSystem X}
    {A A₁ A₂ : Finset α} (hA : A ∈ splitVertexSet r S)
    (hA₁ : A₁ ∈ splitVertexSet r S) (hA₂ : A₂ ∈ splitVertexSet r S)
    {a₁ b₁ a₂ b₂ : α} (ha₁ : a₁ ∈ X.erase r \ A) (hb₁ : b₁ ∈ A)
    (h1 : A₁ = insert a₁ (A.erase b₁))
    (ha₂ : a₂ ∈ X.erase r \ A) (hb₂ : b₂ ∈ A)
    (h2 : A₂ = insert a₂ (A.erase b₂))
    (hout₁ : outDeg r S (A.erase b₁) = 2)
    (hin₁ : inDeg r S (insert a₁ A) = 2)
    (hneq : A₁ ≠ A₂) :
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
  have ha₁n : a₁ ∉ A := (mem_sdiff.mp ha₁).2
  have ha₂n : a₂ ∉ A := (mem_sdiff.mp ha₂).2
  have hAE : A ⊆ X.erase r := subset_erase_of_mem_splitVertexSet hr hA
  constructor
  · rintro rfl
    have ha1b1 : a₁ ≠ b₁ := fun h ↦ ha₁n (h ▸ hb₁)
    have ha1b2 : a₁ ≠ b₂ := fun h ↦ ha₁n (h ▸ hb₂)
    have hsub : ({a₁, b₁, b₂} : Finset α) ⊆
        (insert a₁ A).filter (fun x ↦ (insert a₁ A).erase x ∈ splitVertexSet r S) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxeq | hxeq | hxeq <;> rw [hxeq]
      · exact mem_filter.mpr ⟨mem_insert_self a₁ A, by rw [erase_insert ha₁n]; exact hA⟩
      · refine mem_filter.mpr ⟨mem_insert_of_mem hb₁, ?_⟩
        rw [erase_insert_of_ne ha1b1, ← h1]
        exact hA₁
      · refine mem_filter.mpr ⟨mem_insert_of_mem hb₂, ?_⟩
        rw [erase_insert_of_ne ha1b2, ← h2]
        exact hA₂
    have hle : #({a₁, b₁, b₂} : Finset α) ≤ 2 := by
      have hcard := card_le_card hsub
      rwa [← inDeg_def, hin₁] at hcard
    by_cases hbeq : b₁ = b₂
    · exact hneq (by rw [h1, h2, hbeq])
    · have hc3 : #({a₁, b₁, b₂} : Finset α) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hbeq]
        · simp [ha1b1, ha1b2]
      omega
  · rintro rfl
    have hsub : ({b₁, a₁, a₂} : Finset α) ⊆
        (X.erase r \ A.erase b₁).filter
          (fun x ↦ insert x (A.erase b₁) ∈ splitVertexSet r S) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with hxeq | hxeq | hxeq <;> rw [hxeq]
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAE hb₁, notMem_erase b₁ A⟩,
          by rw [insert_erase hb₁]; exact hA⟩
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha₁).1,
          fun h ↦ ha₁n (mem_of_mem_erase h)⟩, h1 ▸ hA₁⟩
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp ha₂).1,
          fun h ↦ ha₂n (mem_of_mem_erase h)⟩, h2 ▸ hA₂⟩
    have hle : #({b₁, a₁, a₂} : Finset α) ≤ 2 := by
      have hcard := card_le_card hsub
      rwa [← outDeg_def, hout₁] at hcard
    by_cases haeq : a₁ = a₂
    · exact hneq (by rw [h1, h2, haeq])
    · have hc3 : #({b₁, a₁, a₂} : Finset α) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [haeq]
        · simp [show b₁ ≠ a₁ from fun h ↦ ha₁n (h ▸ hb₁),
            show b₁ ≠ a₂ from fun h ↦ ha₂n (h ▸ hb₁)]
      omega

private lemma insert_other_mem_of_partners {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A₁ A₂ : Finset α} (h4 : 4 ≤ #A)
    (hp₁ : IsPartner r S A₁ A) (hp₂ : IsPartner r S A₂ A)
    (hneq : A₁ ≠ A₂) :
    ∃ a₁ b₁ a₂ b₂ c : α,
      a₁ ∈ X.erase r \ A ∧ b₁ ∈ A ∧ A₁ = insert a₁ (A.erase b₁) ∧
      a₂ ∈ X.erase r \ A ∧ b₂ ∈ A ∧ A₂ = insert a₂ (A.erase b₂) ∧
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧
      insert a₁ A ∈ splitVertexSet r S ∧
      insert a₂ A ∈ splitVertexSet r S ∧
      c ∈ X.erase r \ A ∧ c ≠ a₁ ∧ c ≠ a₂ ∧
      insert a₂ A₁ ∈ splitVertexSet r S := by
  have hAmem : A ∈ splitVertexSet r S := hp₁.mem_splitVertexSet
  have hA₁mem : A₁ ∈ splitVertexSet r S := hp₁.isHardSixVertex.mem_splitVertexSet
  have hA₂mem : A₂ ∈ splitVertexSet r S := hp₂.isHardSixVertex.mem_splitVertexSet
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAmem
  obtain ⟨a₁, ha₁, b₁, hb₁, h1, hins₁, _, hout₁, hin₁,
      c₁, c₂, _, _, hc₁, hc₂, hc1a1, hc2a1, hc12, hc1m, hc2m, _⟩ :=
    isPartner_back_data hr hS hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, h2, hins₂, _, _, _,
      _, _, d₁, d₂, _, _, _, _, _, _, _,
      hd₁, hd₂, hd1b2, hd2b2, hd12, hd1m, hd2m⟩ :=
    isPartner_back_data hr hS hp₂
  obtain ⟨ha12, hb12⟩ := ne_of_isPartner_back hr hAmem hA₁mem hA₂mem
    ha₁ hb₁ h1 ha₂ hb₂ h2 hout₁ hin₁ hneq
  have ha₁s := mem_sdiff.mp ha₁
  have ha₂s := mem_sdiff.mp ha₂
  have hc₁s := mem_sdiff.mp hc₁
  have hc₂s := mem_sdiff.mp hc₂
  by_cases ha2c : a₂ = c₁ ∨ a₂ = c₂
  · rcases ha2c with rfl | rfl
    · exact ⟨a₁, b₁, a₂, b₂, c₂, ha₁, hb₁, h1, ha₂, hb₂, h2, ha12, hb12,
        hins₁, hins₂, hc₂, hc2a1, hc12.symm, hc1m⟩
    · exact ⟨a₁, b₁, a₂, b₂, c₁, ha₁, hb₁, h1, ha₂, hb₂, h2, ha12, hb12,
        hins₁, hins₂, hc₁, hc1a1, hc12, hc2m⟩
  · push Not at ha2c
    rcases ha2c with ⟨ha2c1, ha2c2⟩
    have hdisj : ∀ u ∈ A, ∀ v ∈ X.erase r \ A, u ≠ v :=
      fun u hu v hv h ↦ (mem_sdiff.mp hv).2 (h ▸ hu)
    by_cases hb1d : b₁ = d₁ ∨ b₁ = d₂
    · exfalso
      have hb1_er : A₂.erase b₁ ∈ splitVertexSet r S := by
        rcases hb1d with rfl | rfl <;> assumption
      have hcard_sdiff : 2 ≤ #(A \ {b₁, b₂}) := by
        have hsub2 : ({b₁, b₂} : Finset α) ⊆ A := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub2, card_pair hb12]
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_of_two_le_card hcard_sdiff
      rcases mem_sdiff.mp hx with ⟨hxA, hxb12⟩
      rcases mem_sdiff.mp hy with ⟨hyA, hyb12⟩
      simp only [mem_insert, mem_singleton, not_or] at hxb12 hyb12
      have hnd6 : [x, y, b₁, a₂, c₁, c₂].Nodup :=
        nodup_six
          ⟨hxy, hxb12.1, hdisj x hxA a₂ ha₂, hdisj x hxA c₁ hc₁, hdisj x hxA c₂ hc₂⟩
          ⟨hyb12.1, hdisj y hyA a₂ ha₂, hdisj y hyA c₁ hc₁, hdisj y hyA c₂ hc₂⟩
          ⟨hdisj b₁ hb₁ a₂ ha₂, hdisj b₁ hb₁ c₁ hc₁, hdisj b₁ hb₁ c₂ hc₂⟩
          ⟨ha2c1, ha2c2⟩ hc12
      refine not_four_vertices_of_mem_iff hr hS hAmem hb1_er hc1m hc2m
        (hAX hxA) (hAX hyA) (hAX hb₁)
        (erase_subset r X ha₂s.1) (erase_subset r X hc₁s.1) (erase_subset r X hc₂s.1) hnd6
        (Or.inl (mem_six_pos₁ hxA hyA hb₁ ha₂s.2 hc₁s.2 hc₂s.2))
        (Or.inl (mem_six_pos₂
          (mem_erase.mpr ⟨hxb12.1, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxb12.2, hxA⟩)⟩)
          (mem_erase.mpr ⟨hyb12.1, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hyb12.2, hyA⟩)⟩)
          (notMem_erase b₁ A₂)
          (mem_erase.mpr ⟨(hdisj b₁ hb₁ a₂ ha₂).symm, h2 ▸ mem_insert_self a₂ (A.erase b₂)⟩)
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c1.symm hc₁s.2) (mem_of_mem_erase h))
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c2.symm hc₂s.2) (mem_of_mem_erase h))))
        (Or.inl (mem_six_pos₃
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxb12.1, hxA⟩)))
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hyb12.1, hyA⟩)))
          (h1 ▸ notMem_insert2_erase_self (hdisj b₁ hb₁ c₁ hc₁) (hdisj b₁ hb₁ a₁ ha₁))
          (h1 ▸ notMem_insert2_erase ha2c1 ha12.symm ha₂s.2)
          (mem_insert_self c₁ A₁)
          (h1 ▸ notMem_insert2_erase hc12.symm hc2a1 hc₂s.2)))
        (Or.inl (mem_six_pos₄
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxb12.1, hxA⟩)))
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hyb12.1, hyA⟩)))
          (h1 ▸ notMem_insert2_erase_self (hdisj b₁ hb₁ c₂ hc₂) (hdisj b₁ hb₁ a₁ ha₁))
          (h1 ▸ notMem_insert2_erase ha2c2 ha12.symm ha₂s.2)
          (h1 ▸ notMem_insert2_erase hc12 hc1a1 hc₁s.2)
          (mem_insert_self c₂ A₁)))
    · push Not at hb1d
      rcases hb1d with ⟨hb1d1, hb1d2⟩
      exfalso
      have hnd6 : [b₁, a₂, d₁, d₂, c₁, c₂].Nodup :=
        nodup_six
          ⟨hdisj b₁ hb₁ a₂ ha₂, hb1d1, hb1d2, hdisj b₁ hb₁ c₁ hc₁, hdisj b₁ hb₁ c₂ hc₂⟩
          ⟨(hdisj d₁ hd₁ a₂ ha₂).symm, (hdisj d₂ hd₂ a₂ ha₂).symm, ha2c1, ha2c2⟩
          ⟨hd12, hdisj d₁ hd₁ c₁ hc₁, hdisj d₁ hd₁ c₂ hc₂⟩
          ⟨hdisj d₂ hd₂ c₁ hc₁, hdisj d₂ hd₂ c₂ hc₂⟩ hc12
      refine not_four_vertices_of_mem_iff hr hS hd2m hd1m hc2m hc1m
        (hAX hb₁) (erase_subset r X ha₂s.1) (hAX hd₁) (hAX hd₂)
        (erase_subset r X hc₁s.1) (erase_subset r X hc₂s.1) hnd6
        (Or.inl (mem_six_pos₁
          (mem_erase.mpr ⟨hb1d2, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb12, hb₁⟩)⟩)
          (mem_erase.mpr ⟨(hdisj d₂ hd₂ a₂ ha₂).symm, h2 ▸ mem_insert_self a₂ (A.erase b₂)⟩)
          (mem_erase.mpr ⟨hd12, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hd1b2, hd₁⟩)⟩)
          (notMem_erase d₂ A₂)
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c1.symm hc₁s.2) (mem_of_mem_erase h))
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c2.symm hc₂s.2) (mem_of_mem_erase h))))
        (Or.inl (mem_six_pos₂
          (mem_erase.mpr ⟨hb1d1, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb12, hb₁⟩)⟩)
          (mem_erase.mpr ⟨(hdisj d₁ hd₁ a₂ ha₂).symm, h2 ▸ mem_insert_self a₂ (A.erase b₂)⟩)
          (notMem_erase d₁ A₂)
          (mem_erase.mpr ⟨hd12.symm, h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hd2b2, hd₂⟩)⟩)
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c1.symm hc₁s.2) (mem_of_mem_erase h))
          (fun h ↦ (h2 ▸ notMem_insert_erase_of_ne ha2c2.symm hc₂s.2) (mem_of_mem_erase h))))
        (Or.inr (mem_six_neg₃
          (h1 ▸ notMem_insert2_erase_self (hdisj b₁ hb₁ c₂ hc₂) (hdisj b₁ hb₁ a₁ ha₁))
          (h1 ▸ notMem_insert2_erase ha2c2 ha12.symm ha₂s.2)
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb1d1.symm, hd₁⟩)))
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb1d2.symm, hd₂⟩)))
          (h1 ▸ notMem_insert2_erase hc12 hc1a1 hc₁s.2)
          (mem_insert_self c₂ A₁)))
        (Or.inr (mem_six_neg₄
          (h1 ▸ notMem_insert2_erase_self (hdisj b₁ hb₁ c₁ hc₁) (hdisj b₁ hb₁ a₁ ha₁))
          (h1 ▸ notMem_insert2_erase ha2c1 ha12.symm ha₂s.2)
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb1d1.symm, hd₁⟩)))
          (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb1d2.symm, hd₂⟩)))
          (mem_insert_self c₁ A₁)
          (h1 ▸ notMem_insert2_erase hc12.symm hc2a1 hc₂s.2)))

/-- **Lemma 2(iii)** (, repaired for `4 ≤ #A`): no vertex `A` with
`4 ≤ #A` can be a partner of two distinct hard 6-vertices. -/
theorem eq_of_isPartner_of_four_le_card {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A A₁ A₂ : Finset α} (h4 : 4 ≤ #A)
    (hp₁ : IsPartner r S A₁ A) (hp₂ : IsPartner r S A₂ A) :
    A₁ = A₂ := by
  by_contra hneq
  obtain ⟨a₁, b₁, a₂, b₂, c, ha₁, hb₁, h1, ha₂, hb₂, h2, ha12, hb12,
      hins₁, hins₂, hc, hca1, hca2, ha2A1⟩ :=
    insert_other_mem_of_partners hr hS h4 hp₁ hp₂ hneq
  obtain ⟨_, _, _, _, _, _, _, h'2, _, _, h'1, _, _, _, _, _, _, _, ha1A2'⟩ :=
    insert_other_mem_of_partners hr hS h4 hp₂ hp₁ (Ne.symm hneq)
  have ha₁s := mem_sdiff.mp ha₁
  have ha₂s := mem_sdiff.mp ha₂
  have h1_pair := eq_witness_pair_of_insert_erase_eq hb₁ ha₁s.2 (h1.symm.trans h'1)
  have ha1A2 : insert a₁ A₂ ∈ splitVertexSet r S := by
    rw [← h1_pair.2]
    exact ha1A2'
  have hAmem : A ∈ splitVertexSet r S := hp₁.mem_splitVertexSet
  have hAX : A ⊆ X := subset_of_mem_splitVertexSet hr hAmem
  have hcs := mem_sdiff.mp hc
  have hrA : ∀ x ∈ A, r ≠ x := fun x hx h ↦ notMem_of_mem_splitVertexSet hr hAmem (h ▸ hx)
  have hdisj : ∀ x ∈ A, ∀ y ∈ X.erase r \ A, y ≠ x :=
    fun x hx y hy h ↦ (mem_sdiff.mp hy).2 (h ▸ hx)
  have hnd6 : [c, r, a₂, a₁, b₁, b₂].Nodup :=
    nodup_six
      ⟨(mem_erase.mp hcs.1).1, hca2, hca1, hdisj b₁ hb₁ c hc, hdisj b₂ hb₂ c hc⟩
      ⟨(mem_erase.mp ha₂s.1).1.symm, (mem_erase.mp ha₁s.1).1.symm, hrA b₁ hb₁, hrA b₂ hb₂⟩
      ⟨ha12.symm, hdisj b₁ hb₁ a₂ ha₂, hdisj b₂ hb₂ a₂ ha₂⟩
      ⟨hdisj b₁ hb₁ a₁ ha₁, hdisj b₂ hb₂ a₁ ha₁⟩ hb12
  refine not_four_vertices_of_mem_iff hr hS hins₁ hins₂ ha2A1 ha1A2
    (erase_subset r X hcs.1) hr (erase_subset r X ha₂s.1) (erase_subset r X ha₁s.1)
    (hAX hb₁) (hAX hb₂) hnd6
    (Or.inr (mem_six_neg₁
      (fun h ↦ (mem_insert.mp h).elim hca1 hcs.2)
      (notMem_of_mem_splitVertexSet hr hins₁)
      (fun h ↦ (mem_insert.mp h).elim ha12.symm ha₂s.2)
      (mem_insert_self a₁ A) (mem_insert_of_mem hb₁) (mem_insert_of_mem hb₂)))
    (Or.inr (mem_six_neg₂
      (fun h ↦ (mem_insert.mp h).elim hca2 hcs.2)
      (notMem_of_mem_splitVertexSet hr hins₂)
      (mem_insert_self a₂ A)
      (fun h ↦ (mem_insert.mp h).elim ha12 ha₁s.2)
      (mem_insert_of_mem hb₁) (mem_insert_of_mem hb₂)))
    (Or.inr (mem_six_neg₃
      (h1 ▸ notMem_insert2_erase hca2 hca1 hcs.2)
      (notMem_of_mem_splitVertexSet hr ha2A1)
      (mem_insert_self a₂ A₁)
      (mem_insert_of_mem (h1 ▸ mem_insert_self a₁ (A.erase b₁)))
      (h1 ▸ notMem_insert2_erase_self (hdisj b₁ hb₁ a₂ ha₂).symm (hdisj b₁ hb₁ a₁ ha₁).symm)
      (mem_insert_of_mem (h1 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb12.symm, hb₂⟩)))))
    (Or.inr (mem_six_neg₄
      (h2 ▸ notMem_insert2_erase hca1 hca2 hcs.2)
      (notMem_of_mem_splitVertexSet hr ha1A2)
      (mem_insert_of_mem (h2 ▸ mem_insert_self a₂ (A.erase b₂)))
      (mem_insert_self a₁ A₂)
      (mem_insert_of_mem (h2 ▸ mem_insert_of_mem (mem_erase.mpr ⟨hb12, hb₁⟩)))
      (h2 ▸ notMem_insert2_erase_self (hdisj b₂ hb₂ a₁ ha₁).symm (hdisj b₂ hb₂ a₂ ha₂).symm)))

end PartnerUniqueness

end

end Papers.arxiv_2608_23275
