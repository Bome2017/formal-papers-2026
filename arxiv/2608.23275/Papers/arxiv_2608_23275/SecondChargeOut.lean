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

import Mathlib.Tactic.FinCases

/-!
# Second Discharging Step: Case 1 and Out-Degree Branch of Case 2

This module formalizes Case 1 and the out-degree branch of Case 2 in the proof of Lemma 4 from
Section 3 of Wu and Grünewald (`arXiv:2608.23275v1`) under
standard Lean axioms:

* `Papers.arxiv_2608_23275.case1_outDeg_le_two`,
  `Papers.arxiv_2608_23275.case1_inDeg_le_two`: degree bounds for the unique partner in Case 1.
* `Papers.arxiv_2608_23275.exists_partner_deg_le_four_of_not_all_partners`: Case 1, when not
  all cross-pairs are absent, `A` has a partner of degree at most `4`.
* `Papers.arxiv_2608_23275.exists_partner_good_of_two_outDeg_three`: Case 2 out-degree branch,
  when all cross-pairs are absent and two distinct partners have out-degree `3`, `A` has a partner
  either of degree at most `4` or with an out-neighbour of in-degree `1`.

## Source correspondence

`2-wc_0726.tex`:

* Section 3, Lemma 4 (, L228–302):
  `case1_outDeg_le_two`, `case1_inDeg_le_two`,
  `exists_partner_deg_le_four_of_not_all_partners`,
  `exists_partner_good_of_two_outDeg_three`.
-/

open Finset Function

namespace Papers.arxiv_2608_23275

public section

section Helpers

variable {α : Type*}

private lemma a_mem_of_w [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {a : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2}) (i : Fin 3) :
    a i ∈ A ∧ A.erase (a i) ∈ splitVertexSet r S :=
  mem_filter.mp (hin ▸ (by fin_cases i <;> simp : a i ∈ ({a 0, a 1, a 2} : Finset α)))

private lemma b_mem_of_w [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∈ X.erase r \ A ∧ insert (b j) A ∈ splitVertexSet r S :=
  mem_filter.mp (hout ▸ (by fin_cases j <;> simp : b j ∈ ({b 0, b 1, b 2} : Finset α)))

private lemma b_notMem [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∉ A := (mem_sdiff.mp (b_mem_of_w hout j).1).2

private lemma b_memX [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ∈ X := erase_subset r X (mem_sdiff.mp (b_mem_of_w hout j).1).1

private lemma b_ne_r [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {b : Fin 3 → α}
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (j : Fin 3) : b j ≠ r := (mem_erase.mp (mem_sdiff.mp (b_mem_of_w hout j).1).1).1

private lemma a_ne_b [DecidableEq α] {X : Finset α} {r : α} {S : SplitSystem X}
    {A : Finset α} {a b : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (i j : Fin 3) : a i ≠ b j := fun h ↦ b_notMem hout j (h ▸ (a_mem_of_w hin i).1)

private lemma inj_of_nodup_triple {f : Fin 3 → α} (hf : [f 0, f 1, f 2].Nodup) :
    Injective f := by
  rcases nodup_triple_iff.mp hf with ⟨⟨h01, h02⟩, h12⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h12 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h12

private lemma perm_nodup_triple {f : Fin 3 → α} (hf : [f 0, f 1, f 2].Nodup)
    {i₀ i₁ i₂ : Fin 3} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    [f i₀, f i₁, f i₂].Nodup :=
  let h := inj_of_nodup_triple hf
  nodup_triple_iff.mpr ⟨⟨h.ne h01, h.ne h02⟩, h.ne h12⟩

private lemma perm_triple_finset [DecidableEq α] {f : Fin 3 → α} {i₀ i₁ i₂ : Fin 3}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ({f i₀, f i₁, f i₂} : Finset α) = {f 0, f 1, f 2} := by
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    first | contradiction | (ext w; simp only [mem_insert, mem_singleton]; tauto)

private lemma fin3_third_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact ⟨0, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

private lemma fin3_cycle_pair {R : Fin 3 → Fin 3 → Prop}
    (h01 : R 0 2 ∨ R 1 2) (h12 : R 1 0 ∨ R 2 0) (h20 : R 2 1 ∨ R 0 1) :
    ∃ i₀ i₁ i₂ : Fin 3, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ R i₀ i₂ ∧ R i₁ i₀ := by
  rcases h01 with h02 | h12'
  · rcases h12 with h10 | h20'
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h02, h10⟩
    · rcases h20 with h21 | h01'
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h21, h02⟩
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h01', h20'⟩
  · rcases h12 with h10 | h20'
    · rcases h20 with h21 | h01'
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h10, h21⟩
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h12', h01'⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h20', h12'⟩

private lemma nodup_append_disj {A : Finset α} {l₁ l₂ : List α} (hl₁ : l₁.Nodup) (hl₂ : l₂.Nodup)
    (h1 : ∀ x ∈ l₁, x ∈ A) (h2 : ∀ y ∈ l₂, y ∉ A) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨hl₁, hl₂, fun x hx y hy h ↦ h2 y hy (h ▸ h1 x hx)⟩

private lemma nodup_3_3 (A : Finset α) {x₁ x₂ x₃ y₁ y₂ y₃ : α} {l : List α}
    (hp : ([x₁, x₂, x₃] ++ [y₁, y₂, y₃]).Perm l) (hx : [x₁, x₂, x₃].Nodup)
    (hy : [y₁, y₂, y₃].Nodup) (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hx3 : x₃ ∈ A)
    (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) (hy3 : y₃ ∉ A) : l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj hx hy
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂ ∨ _ = x₃) with rfl | rfl | rfl <;>
      assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂ ∨ _ = y₃) with rfl | rfl | rfl <;>
      assumption)

private lemma nodup_4_2 (A : Finset α) {x₁ x₂ x₃ x₄ y₁ y₂ : α} {l : List α}
    (hp : ([x₁, x₂, x₃, x₄] ++ [y₁, y₂]).Perm l) (hx : [x₁, x₂, x₃, x₄].Nodup) (hy12 : y₁ ≠ y₂)
    (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hx3 : x₃ ∈ A) (hx4 : x₄ ∈ A) (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) :
    l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj hx (by simp [hy12])
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂ ∨ _ = x₃ ∨ _ = x₄) with
      rfl | rfl | rfl | rfl <;> assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂) with rfl | rfl <;> assumption)

private lemma nodup_2_4 (A : Finset α) {x₁ x₂ y₁ y₂ y₃ y₄ : α} {l : List α}
    (hp : ([x₁, x₂] ++ [y₁, y₂, y₃, y₄]).Perm l) (hx12 : x₁ ≠ x₂) (hy : [y₁, y₂, y₃, y₄].Nodup)
    (hx1 : x₁ ∈ A) (hx2 : x₂ ∈ A) (hy1 : y₁ ∉ A) (hy2 : y₂ ∉ A) (hy3 : y₃ ∉ A) (hy4 : y₄ ∉ A) :
    l.Nodup :=
  (List.Perm.nodup_iff hp).mp <| nodup_append_disj (by simp [hx12]) hy
    (fun _ h ↦ by rcases (by simpa using h : _ = x₁ ∨ _ = x₂) with rfl | rfl <;> assumption)
    (fun _ h ↦ by rcases (by simpa using h : _ = y₁ ∨ _ = y₂ ∨ _ = y₃ ∨ _ = y₄) with
      rfl | rfl | rfl | rfl <;> assumption)

private lemma exists_fourth_mem {A : Finset α} (h4 : 4 ≤ #A) (x₁ x₂ x₃ : α) :
    ∃ a₄ ∈ A, a₄ ≠ x₁ ∧ a₄ ≠ x₂ ∧ a₄ ≠ x₃ := by
  classical
  have hle : ∀ (s : Finset α) (x : α), #s - 1 ≤ #(s.erase x) := fun s x ↦ by
    by_cases hx : x ∈ s
    · rw [card_erase_of_mem hx]
    · rw [erase_eq_of_notMem hx]; omega
  have h1 := hle A x₁; have h2 := hle (A.erase x₁) x₂; have h3 := hle ((A.erase x₁).erase x₂) x₃
  rcases card_pos.mp (by omega : 0 < #(((A.erase x₁).erase x₂).erase x₃)) with ⟨a₄, ha₄⟩
  rcases mem_erase.mp ha₄ with ⟨h3', ha₄'⟩
  rcases mem_erase.mp ha₄' with ⟨h2', ha₄''⟩
  rcases mem_erase.mp ha₄'' with ⟨h1', ha₄A⟩
  exact ⟨a₄, ha₄A, h1', h2', h3'⟩

private lemma exists_two_out_of_three_le_outDeg [DecidableEq α] {X : Finset α} {r : α}
    (hr : r ∈ X) {S : SplitSystem X} {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α}
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (i : Fin 3) (hout3 : 3 ≤ outDeg r S (insert (b i) (A.erase (a i)))) :
    ∃ c₁ c₂ : α, c₁ ≠ c₂ ∧ c₁ ∈ X.erase r \ A ∧ c₂ ∈ X.erase r \ A ∧
      c₁ ≠ b i ∧ c₂ ≠ b i ∧
      insert c₁ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S ∧
      insert c₂ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S := by
  let P := insert (b i) (A.erase (a i))
  have ha := a_mem_of_w hin i; have hb := b_mem_of_w hout i
  have haX : a i ∈ X.erase r := subset_erase_of_mem_splitVertexSet hr hA ha.1
  have hab : a i ≠ b i := a_ne_b hin hout i i
  let F := (X.erase r \ P).filter (fun c ↦ insert c P ∈ splitVertexSet r S)
  have haF : a i ∈ F := mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨haX, by simp [P, hab]⟩, by rw [insert_comm, insert_erase ha.1]; exact hb.2⟩
  have hF3 : 3 ≤ #F := by dsimp only [F, P]; rwa [← outDeg_def]
  obtain ⟨c₁, c₂, hc₁e, hc₂e, hc12⟩ :=
    exists_two_of_two_le_card (by rw [card_erase_of_mem haF]; omega : 2 ≤ #(F.erase (a i)))
  rcases mem_erase.mp hc₁e with ⟨hc1a, hc₁F⟩; rcases mem_erase.mp hc₂e with ⟨hc2a, hc₂F⟩
  rcases mem_filter.mp hc₁F with ⟨hc₁s, hc₁V⟩; rcases mem_filter.mp hc₂F with ⟨hc₂s, hc₂V⟩
  rcases mem_sdiff.mp hc₁s with ⟨hc₁X, hc₁P⟩; rcases mem_sdiff.mp hc₂s with ⟨hc₂X, hc₂P⟩
  exact ⟨c₁, c₂, hc12,
    mem_sdiff.mpr ⟨hc₁X, fun h ↦ hc₁P (mem_insert_of_mem (mem_erase.mpr ⟨hc1a, h⟩))⟩,
    mem_sdiff.mpr ⟨hc₂X, fun h ↦ hc₂P (mem_insert_of_mem (mem_erase.mpr ⟨hc2a, h⟩))⟩,
    fun h ↦ hc₁P (h ▸ mem_insert_self _ _), fun h ↦ hc₂P (h ▸ mem_insert_self _ _), hc₁V, hc₂V⟩

private lemma exists_in_of_two_le_inDeg [DecidableEq α] {X : Finset α} {r : α}
    {S : SplitSystem X} {A : Finset α} {a b : α} (hAer : A.erase a ∈ splitVertexSet r S)
    (hbA : b ∉ A) (hin2 : 2 ≤ inDeg r S (insert b (A.erase a))) :
    ∃ d₁ ∈ A.erase a, (insert b (A.erase a)).erase d₁ ∈ splitVertexSet r S := by
  let P := insert b (A.erase a)
  let F := P.filter (fun d ↦ P.erase d ∈ splitVertexSet r S)
  have hbF : b ∈ F := mem_filter.mpr
    ⟨mem_insert_self _ _, by simp [P, erase_insert (fun h ↦ hbA (mem_of_mem_erase h)), hAer]⟩
  have hF2 : 2 ≤ #F := by dsimp only [F, P]; rwa [← inDeg_def]
  rcases card_pos.mp (by rw [card_erase_of_mem hbF]; omega : 0 < #(F.erase b)) with ⟨d₁, hd₁e⟩
  rcases mem_erase.mp hd₁e with ⟨hd1b, hd₁F⟩
  rcases mem_filter.mp hd₁F with ⟨hd₁P, hd₁V⟩
  exact ⟨d₁, (mem_insert.mp hd₁P).resolve_left hd1b, hd₁V⟩

private lemma exists_two_in_of_three_le_inDeg [DecidableEq α] {X : Finset α} {r : α}
    {S : SplitSystem X} {A : Finset α} {a b : α} (hAer : A.erase a ∈ splitVertexSet r S)
    (hbA : b ∉ A) (hin3 : 3 ≤ inDeg r S (insert b (A.erase a))) :
    ∃ d₁ d₂ : α, d₁ ≠ d₂ ∧ d₁ ∈ A.erase a ∧ d₂ ∈ A.erase a ∧
      (insert b (A.erase a)).erase d₁ ∈ splitVertexSet r S ∧
      (insert b (A.erase a)).erase d₂ ∈ splitVertexSet r S := by
  let P := insert b (A.erase a)
  let F := P.filter (fun d ↦ P.erase d ∈ splitVertexSet r S)
  have hbF : b ∈ F := mem_filter.mpr
    ⟨mem_insert_self _ _, by simp [P, erase_insert (fun h ↦ hbA (mem_of_mem_erase h)), hAer]⟩
  have hF3 : 3 ≤ #F := by dsimp only [F, P]; rwa [← inDeg_def]
  obtain ⟨d₁, d₂, hd₁e, hd₂e, hd12⟩ :=
    exists_two_of_two_le_card (by rw [card_erase_of_mem hbF]; omega : 2 ≤ #(F.erase b))
  rcases mem_erase.mp hd₁e with ⟨hd1b, hd₁F⟩; rcases mem_erase.mp hd₂e with ⟨hd2b, hd₂F⟩
  rcases mem_filter.mp hd₁F with ⟨hd₁P, hd₁V⟩; rcases mem_filter.mp hd₂F with ⟨hd₂P, hd₂V⟩
  exact ⟨d₁, d₂, hd12, (mem_insert.mp hd₁P).resolve_left hd1b,
    (mem_insert.mp hd₂P).resolve_left hd2b, hd₁V, hd₂V⟩

private lemma mie [DecidableEq α] {B : Finset α} {x y z : α} (hxz : x ≠ z) (hx : x ∈ B) :
    x ∈ insert y (B.erase z) := mem_insert_of_mem (mem_erase.mpr ⟨hxz, hx⟩)

private lemma nie [DecidableEq α] {B : Finset α} {x y z : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y (B.erase z) := by simp [hxy, hx]

private lemma zie [DecidableEq α] {B : Finset α} {y z : α} (hzy : z ≠ y) :
    z ∉ insert y (B.erase z) := by simp [hzy]

private lemma miie [DecidableEq α] {B : Finset α} {c x y z : α} (hxz : x ≠ z) (hx : x ∈ B) :
    x ∈ insert c (insert y (B.erase z)) := mem_insert_of_mem (mie hxz hx)

private lemma niie [DecidableEq α] {B : Finset α} {c x y z : α} (hxc : x ≠ c) (hxy : x ≠ y)
    (hx : x ∉ B) : x ∉ insert c (insert y (B.erase z)) := by simp [hxc, hxy, hx]

private lemma ziie [DecidableEq α] {B : Finset α} {c y z : α} (hzc : z ≠ c) (hzy : z ≠ y) :
    z ∉ insert c (insert y (B.erase z)) := by simp [hzc, hzy]

private lemma me_y [DecidableEq α] {B : Finset α} {y z w : α} (hyw : y ≠ w) :
    y ∈ (insert y (B.erase z)).erase w := mem_erase.mpr ⟨hyw, mem_insert_self _ _⟩

private lemma meie [DecidableEq α] {B : Finset α} {x y z w : α} (hxw : x ≠ w) (hxz : x ≠ z)
    (hx : x ∈ B) : x ∈ (insert y (B.erase z)).erase w := mem_erase.mpr ⟨hxw, mie hxz hx⟩

private lemma neie [DecidableEq α] {B : Finset α} {x y z w : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ (insert y (B.erase z)).erase w := fun h ↦ nie hxy hx (mem_of_mem_erase h)

private lemma meie_i [DecidableEq α] {B : Finset α} {c x y z w : α} (hxw : x ≠ w) (hxz : x ≠ z)
    (hx : x ∈ B) : x ∈ insert c ((insert y (B.erase z)).erase w) :=
  mem_insert_of_mem (meie hxw hxz hx)

private lemma nieie [DecidableEq α] {B : Finset α} {c x y z w : α} (hxc : x ≠ c) (hxy : x ≠ y)
    (hx : x ∉ B) : x ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hxc, hxy, hx]

private lemma wieie [DecidableEq α] {B : Finset α} {c y z w : α} (hwc : w ≠ c) :
    w ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hwc]

private lemma zieie [DecidableEq α] {B : Finset α} {c y z w : α} (hzc : z ≠ c) (hzy : z ≠ y) :
    z ∉ insert c ((insert y (B.erase z)).erase w) := by simp [hzc, hzy]

private lemma a_ne_notMem {A : Finset α} {x y : α} (hx : x ∈ A) (hy : y ∉ A) : x ≠ y :=
  fun h ↦ hy (h ▸ hx)

private lemma ni [DecidableEq α] {B : Finset α} {x y : α} (hxy : x ≠ y) (hx : x ∉ B) :
    x ∉ insert y B := by simp [hxy, hx]

private lemma nodup_quad_iff {x₁ x₂ x₃ x₄ : α} :
    [x₁, x₂, x₃, x₄].Nodup ↔ (x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄) ∧ (x₂ ≠ x₃ ∧ x₂ ≠ x₄) ∧ x₃ ≠ x₄ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]

private lemma refute_pos4 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∈ S₁ ∧ v ∈ S₁ ∧ z₁ ∈ S₁ ∧ z₂ ∉ S₁ ∧ z₃ ∉ S₁ ∧ z₄ ∉ S₁)
    (p2 : u ∈ S₂ ∧ v ∈ S₂ ∧ z₁ ∉ S₂ ∧ z₂ ∈ S₂ ∧ z₃ ∉ S₂ ∧ z₄ ∉ S₂)
    (p3 : u ∈ S₃ ∧ v ∈ S₃ ∧ z₁ ∉ S₃ ∧ z₂ ∉ S₃ ∧ z₃ ∈ S₃ ∧ z₄ ∉ S₃)
    (p4 : u ∈ S₄ ∧ v ∈ S₄ ∧ z₁ ∉ S₄ ∧ z₂ ∉ S₄ ∧ z₃ ∉ S₄ ∧ z₄ ∈ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h1 p1.1) (sub h1 p1.2.1) (sub h1 p1.2.2.1)
    (sub h2 p2.2.2.2.1) (sub h3 p3.2.2.2.2.1) (sub h4 p4.2.2.2.2.2) hnd
    (Or.inl (mem_six_pos₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inl (mem_six_pos₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inl (mem_six_pos₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inl (mem_six_pos₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_neg4 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (huX : u ∈ X) (hvX : v ∈ X) (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∉ S₁ ∧ v ∉ S₁ ∧ z₁ ∉ S₁ ∧ z₂ ∈ S₁ ∧ z₃ ∈ S₁ ∧ z₄ ∈ S₁)
    (p2 : u ∉ S₂ ∧ v ∉ S₂ ∧ z₁ ∈ S₂ ∧ z₂ ∉ S₂ ∧ z₃ ∈ S₂ ∧ z₄ ∈ S₂)
    (p3 : u ∉ S₃ ∧ v ∉ S₃ ∧ z₁ ∈ S₃ ∧ z₂ ∈ S₃ ∧ z₃ ∉ S₃ ∧ z₄ ∈ S₃)
    (p4 : u ∉ S₄ ∧ v ∉ S₄ ∧ z₁ ∈ S₄ ∧ z₂ ∈ S₄ ∧ z₃ ∈ S₄ ∧ z₄ ∉ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4
    huX hvX (sub h2 p2.2.2.1) (sub h1 p1.2.2.2.1) (sub h1 p1.2.2.2.2.1) (sub h1 p1.2.2.2.2.2) hnd
    (Or.inr (mem_six_neg₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inr (mem_six_neg₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inr (mem_six_neg₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inr (mem_six_neg₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_neg2_pos2 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {S₁ S₂ S₃ S₄ : Finset α} {u v z₁ z₂ z₃ z₄ : α}
    (h1 : S₁ ∈ splitVertexSet r S) (h2 : S₂ ∈ splitVertexSet r S)
    (h3 : S₃ ∈ splitVertexSet r S) (h4 : S₄ ∈ splitVertexSet r S)
    (hnd : [u, v, z₁, z₂, z₃, z₄].Nodup)
    (p1 : u ∉ S₁ ∧ v ∉ S₁ ∧ z₁ ∉ S₁ ∧ z₂ ∈ S₁ ∧ z₃ ∈ S₁ ∧ z₄ ∈ S₁)
    (p2 : u ∉ S₂ ∧ v ∉ S₂ ∧ z₁ ∈ S₂ ∧ z₂ ∉ S₂ ∧ z₃ ∈ S₂ ∧ z₄ ∈ S₂)
    (p3 : u ∈ S₃ ∧ v ∈ S₃ ∧ z₁ ∉ S₃ ∧ z₂ ∉ S₃ ∧ z₃ ∈ S₃ ∧ z₄ ∉ S₃)
    (p4 : u ∈ S₄ ∧ v ∈ S₄ ∧ z₁ ∉ S₄ ∧ z₂ ∉ S₄ ∧ z₃ ∉ S₄ ∧ z₄ ∈ S₄) : False :=
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h3 p3.1) (sub h3 p3.2.1) (sub h2 p2.2.2.1)
    (sub h1 p1.2.2.2.1) (sub h3 p3.2.2.2.2.1) (sub h4 p4.2.2.2.2.2) hnd
    (Or.inr (mem_six_neg₁ p1.1 p1.2.1 p1.2.2.1 p1.2.2.2.1 p1.2.2.2.2.1 p1.2.2.2.2.2))
    (Or.inr (mem_six_neg₂ p2.1 p2.2.1 p2.2.2.1 p2.2.2.2.1 p2.2.2.2.2.1 p2.2.2.2.2.2))
    (Or.inl (mem_six_pos₃ p3.1 p3.2.1 p3.2.2.1 p3.2.2.2.1 p3.2.2.2.2.1 p3.2.2.2.2.2))
    (Or.inl (mem_six_pos₄ p4.1 p4.2.1 p4.2.2.1 p4.2.2.2.1 p4.2.2.2.2.1 p4.2.2.2.2.2))

private lemma refute_in2_out2 [DecidableEq α] {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A S₁ S₂ T₁ T₂ : Finset α} {u v d₂ d₁ y₂ y₁ : α}
    (h1 : S₁.erase d₁ ∈ splitVertexSet r S) (h2 : S₂.erase d₂ ∈ splitVertexSet r S)
    (h3 : T₁ ∈ splitVertexSet r S) (h4 : T₂ ∈ splitVertexSet r S)
    (hA1 : [u, d₂, d₁].Nodup) (hA2 : [v, y₂, y₁].Nodup)
    (huA : u ∈ A) (hd2A : d₂ ∈ A) (hd1A : d₁ ∈ A) (hvA : v ∉ A) (hy2A : y₂ ∉ A) (hy1A : y₁ ∉ A)
    (hs1 : u ∈ S₁ ∧ v ∈ S₁ ∧ d₂ ∈ S₁ ∧ y₂ ∉ S₁ ∧ y₁ ∉ S₁)
    (hs2 : u ∈ S₂ ∧ v ∈ S₂ ∧ d₁ ∈ S₂ ∧ y₂ ∉ S₂ ∧ y₁ ∉ S₂)
    (ht1 : u ∉ T₁ ∧ v ∉ T₁ ∧ d₂ ∈ T₁ ∧ d₁ ∈ T₁ ∧ y₂ ∉ T₁ ∧ y₁ ∈ T₁)
    (ht2 : u ∉ T₂ ∧ v ∉ T₂ ∧ d₂ ∈ T₂ ∧ d₁ ∈ T₂ ∧ y₂ ∈ T₂ ∧ y₁ ∉ T₂) :
    False := by
  have hp : ([u, d₂, d₁] ++ [v, y₂, y₁]).Perm [u, v, d₂, d₁, y₂, y₁] := by
    simpa using (by decide : ([0, 2, 3, 1, 4, 5] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![u, v, d₂, d₁, y₂, y₁]
  have hnd := nodup_3_3 A hp hA1 hA2 huA hd2A hd1A hvA hy2A hy1A
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd'
  rcases hnd' with ⟨⟨_, hud2, hud1, _⟩, ⟨hvd2, hvd1, _⟩, ⟨hd2d1, _⟩, _⟩
  have sub : ∀ {T : Finset α}, T ∈ splitVertexSet r S → T ⊆ X :=
    fun hT ↦ subset_of_mem_splitVertexSet hr hT
  have hu1 := mem_erase.mpr ⟨hud1, hs1.1⟩; have hv1 := mem_erase.mpr ⟨hvd1, hs1.2.1⟩
  have hd21 := mem_erase.mpr ⟨hd2d1, hs1.2.2.1⟩
  have hd12 := mem_erase.mpr ⟨Ne.symm hd2d1, hs2.2.2.1⟩
  refine not_four_vertices_of_mem_iff hr hS h1 h2 h3 h4 (sub h1 hu1) (sub h1 hv1) (sub h1 hd21)
    (sub h2 hd12) (sub h4 ht2.2.2.2.2.1) (sub h3 ht1.2.2.2.2.2) hnd
    (Or.inl (mem_six_pos₁ hu1 hv1 hd21 (notMem_erase _ _)
      (fun h ↦ hs1.2.2.2.1 (mem_of_mem_erase h)) (fun h ↦ hs1.2.2.2.2 (mem_of_mem_erase h))))
    (Or.inl (mem_six_pos₂ (mem_erase.mpr ⟨hud2, hs2.1⟩) (mem_erase.mpr ⟨hvd2, hs2.2.1⟩)
      (notMem_erase _ _) hd12
      (fun h ↦ hs2.2.2.2.1 (mem_of_mem_erase h)) (fun h ↦ hs2.2.2.2.2 (mem_of_mem_erase h))))
    (Or.inr (mem_six_neg₃ ht1.1 ht1.2.1 ht1.2.2.1 ht1.2.2.2.1 ht1.2.2.2.2.1 ht1.2.2.2.2.2))
    (Or.inr (mem_six_neg₄ ht2.1 ht2.2.1 ht2.2.2.1 ht2.2.2.2.1 ht2.2.2.2.2.1 ht2.2.2.2.2.2))

end Helpers

section CaseOne

variable {α : Type*} [DecidableEq α]

/-- Case 1 out-degree bound in Lemma 4: if
`insert (b 1) (A.erase (a 0)) ∈ splitVertexSet r S`, then
`outDeg r S (insert (b 2) (A.erase (a 2))) ≤ 2`. -/
theorem case1_outDeg_le_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α}
    (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (h10 : insert (b 1) (A.erase (a 0)) ∈ splitVertexSet r S) :
    outDeg r S (insert (b 2) (A.erase (a 2))) ≤ 2 := by
  by_contra hgt
  have hrA := notMem_of_mem_splitVertexSet hr hA
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun i ↦ (a_mem_of_w hin i).1; have hbA := b_notMem hout
  have hbX := b_memX hout; have hab := a_ne_b hin hout
  obtain ⟨c₁, c₂, hc12, hc₁s, hc₂s, hc1b2, hc2b2, hc₁V, hc₂V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout 2 (by omega)
  rcases mem_sdiff.mp hc₁s with ⟨_, hc1A⟩; rcases mem_sdiff.mp hc₂s with ⟨_, hc2A⟩
  by_cases hb1c : b 1 = c₁ ∨ b 1 = c₂
  · have hP2b1 : insert (b 1) (insert (b 2) (A.erase (a 2))) ∈ splitVertexSet r S := by
      rcases hb1c with rfl | rfl <;> assumption
    have hp : ([a 1, a 0, a 2] ++ [b 0, r, b 1]).Perm [b 0, r, a 1, a 0, b 1, a 2] := by
      simpa using (by decide : ([2, 3, 5, 0, 1, 4] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
        ![b 0, r, a 1, a 0, b 1, a 2]
    have hnd := nodup_3_3 A hp (perm_nodup_triple ha_nd (by decide) (by decide) (by decide))
      (nodup_triple_iff.mpr ⟨⟨b_ne_r hout 0, hbi.ne (by decide)⟩, (b_ne_r hout 1).symm⟩)
      (ha 1) (ha 0) (ha 2) (hbA 0) hrA (hbA 1)
    have hnr : ∀ V ∈ splitVertexSet r S, r ∉ V := fun V hV ↦ notMem_of_mem_splitVertexSet hr hV
    refine refute_neg4 hr hS (hdiag 1) h10 hA hP2b1 (hbX 0) hr hnd
      ⟨nie (hbi.ne (by decide)) (hbA 0), hnr _ (hdiag 1), zie (hab 1 1),
        mie (hai.ne (by decide)) (ha 0), mem_insert_self _ _, mie (hai.ne (by decide)) (ha 2)⟩
      ⟨nie (hbi.ne (by decide)) (hbA 0), hnr _ h10, mie (hai.ne (by decide)) (ha 1),
        zie (hab 0 1), mem_insert_self _ _, mie (hai.ne (by decide)) (ha 2)⟩
      ⟨hbA 0, hrA, ha 1, ha 0, hbA 1, ha 2⟩
      ⟨niie (hbi.ne (by decide)) (hbi.ne (by decide)) (hbA 0), hnr _ hP2b1,
        miie (hai.ne (by decide)) (ha 1), miie (hai.ne (by decide)) (ha 0),
        mem_insert_self _ _, ziie (hab 2 1) (hab 2 2)⟩
  · push Not at hb1c
    have hp : ([a 2, a 0, a 1] ++ [b 1, c₂, c₁]).Perm [b 1, a 2, c₂, c₁, a 0, a 1] := by
      simpa using (by decide : ([1, 4, 5, 0, 2, 3] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
        ![b 1, a 2, c₂, c₁, a 0, a 1]
    have hnd := nodup_3_3 A hp (perm_nodup_triple ha_nd (by decide) (by decide) (by decide))
      (nodup_triple_iff.mpr ⟨⟨hb1c.2, hb1c.1⟩, hc12.symm⟩)
      (ha 2) (ha 0) (ha 1) (hbA 1) hc2A hc1A
    refine refute_neg2_pos2 hr hS hc₁V hc₂V (hdiag 1) h10 hnd
      ⟨niie hb1c.1 (hbi.ne (by decide)) (hbA 1), ziie (a_ne_notMem (ha 2) hc1A) (hab 2 2),
        niie hc12.symm hc2b2 hc2A, mem_insert_self _ _, miie (hai.ne (by decide)) (ha 0),
        miie (hai.ne (by decide)) (ha 1)⟩
      ⟨niie hb1c.2 (hbi.ne (by decide)) (hbA 1), ziie (a_ne_notMem (ha 2) hc2A) (hab 2 2),
        mem_insert_self _ _, niie hc12 hc1b2 hc1A, miie (hai.ne (by decide)) (ha 0),
        miie (hai.ne (by decide)) (ha 1)⟩
      ⟨mem_insert_self _ _, mie (hai.ne (by decide)) (ha 2), nie hb1c.2.symm hc2A,
        nie hb1c.1.symm hc1A, mie (hai.ne (by decide)) (ha 0), zie (hab 1 1)⟩
      ⟨mem_insert_self _ _, mie (hai.ne (by decide)) (ha 2), nie hb1c.2.symm hc2A,
        nie hb1c.1.symm hc1A, zie (hab 0 1), mie (hai.ne (by decide)) (ha 1)⟩

/-- Case 1 in-degree bound in Lemma 4: if `4 ≤ #A` and
`insert (b 1) (A.erase (a 0)) ∈ splitVertexSet r S`, then
`inDeg r S (insert (b 2) (A.erase (a 2))) ≤ 2`. -/
theorem case1_inDeg_le_two {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A)
    {a b : Fin 3 → α}
    (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (h10 : insert (b 1) (A.erase (a 0)) ∈ splitVertexSet r S) :
    inDeg r S (insert (b 2) (A.erase (a 2))) ≤ 2 := by
  by_contra hgt
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun i ↦ (a_mem_of_w hin i).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  obtain ⟨d₁, d₂, hd12, hd₁e, hd₂e, hd₁V, hd₂V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin 2).2 (hbA 2) (by omega)
  rcases mem_erase.mp hd₁e with ⟨hd1a2, hd₁A⟩; rcases mem_erase.mp hd₂e with ⟨hd2a2, hd₂A⟩
  by_cases ha0d : a 0 = d₁ ∨ a 0 = d₂
  · have hP2a0 : (insert (b 2) (A.erase (a 2))).erase (a 0) ∈ splitVertexSet r S := by
      rcases ha0d with rfl | rfl <;> assumption
    obtain ⟨a₄, ha₄A, ha40, ha41, ha42⟩ := exists_fourth_mem h4 (a 0) (a 1) (a 2)
    have hp : ([a 1, a₄, a 0] ++ [b 1, b 0, b 2]).Perm [a 1, a₄, b 1, b 0, a 0, b 2] := by
      simpa using (by decide : ([0, 1, 4, 2, 3, 5] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
        ![a 1, a₄, b 1, b 0, a 0, b 2]
    have hnd := nodup_3_3 A hp
      (nodup_triple_iff.mpr ⟨⟨ha41.symm, hai.ne (by decide)⟩, ha40⟩)
      (perm_nodup_triple hb_nd (by decide) (by decide) (by decide))
      (ha 1) ha₄A (ha 0) (hbA 1) (hbA 0) (hbA 2)
    refine refute_pos4 hr hS h10 (hdiag 0) hA hP2a0 hnd
      ⟨mie (hai.ne (by decide)) (ha 1), mie ha40 ha₄A, mem_insert_self _ _,
        nie (hbi.ne (by decide)) (hbA 0), zie (hab 0 1), nie (hbi.ne (by decide)) (hbA 2)⟩
      ⟨mie (hai.ne (by decide)) (ha 1), mie ha40 ha₄A, nie (hbi.ne (by decide)) (hbA 1),
        mem_insert_self _ _, zie (hab 0 0), nie (hbi.ne (by decide)) (hbA 2)⟩
      ⟨ha 1, ha₄A, hbA 1, hbA 0, ha 0, hbA 2⟩
      ⟨meie (hai.ne (by decide)) (hai.ne (by decide)) (ha 1), meie ha40 ha42 ha₄A,
        neie (hbi.ne (by decide)) (hbA 1), neie (hbi.ne (by decide)) (hbA 0),
        notMem_erase _ _, me_y (hab 0 2).symm⟩
  · push Not at ha0d
    exact refute_in2_out2 hr hS hd₁V hd₂V h10 (hdiag 0)
      (nodup_triple_iff.mpr ⟨⟨ha0d.2, ha0d.1⟩, hd12.symm⟩)
      (perm_nodup_triple hb_nd (by decide) (by decide) (by decide))
      (ha 0) hd₂A hd₁A (hbA 2) (hbA 0) (hbA 1)
      ⟨mie (hai.ne (by decide)) (ha 0), mem_insert_self _ _, mie hd2a2 hd₂A,
        nie (hbi.ne (by decide)) (hbA 0), nie (hbi.ne (by decide)) (hbA 1)⟩
      ⟨mie (hai.ne (by decide)) (ha 0), mem_insert_self _ _, mie hd1a2 hd₁A,
        nie (hbi.ne (by decide)) (hbA 0), nie (hbi.ne (by decide)) (hbA 1)⟩
      ⟨zie (hab 0 1), nie (hbi.ne (by decide)) (hbA 2), mie ha0d.2.symm hd₂A,
        mie ha0d.1.symm hd₁A, nie (hbi.ne (by decide)) (hbA 0), mem_insert_self _ _⟩
      ⟨zie (hab 0 0), nie (hbi.ne (by decide)) (hbA 2), mie ha0d.2.symm hd₂A,
        mie ha0d.1.symm hd₁A, mem_insert_self _ _, nie (hbi.ne (by decide)) (hbA 1)⟩

private lemma refute_path2_cross {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup)
    (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    {i₁ i₂ i₃ j₁ j₂ j₃ : Fin 3} (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    (hj12 : j₁ ≠ j₂) (hj13 : j₁ ≠ j₃) (hj23 : j₂ ≠ j₃)
    (h11 : insert (b j₁) (A.erase (a i₁)) ∈ splitVertexSet r S)
    (h12 : insert (b j₂) (A.erase (a i₁)) ∈ splitVertexSet r S)
    (h23 : insert (b j₃) (A.erase (a i₂)) ∈ splitVertexSet r S)
    (h33 : insert (b j₃) (A.erase (a i₃)) ∈ splitVertexSet r S) : False := by
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun i ↦ (a_mem_of_w hin i).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  have hp : ([a i₁, a i₂, a i₃] ++ [b j₃, b j₂, b j₁]).Perm
      [a i₁, b j₃, b j₂, b j₁, a i₂, a i₃] := by
    simpa using (by decide : ([0, 4, 5, 1, 2, 3] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![a i₁, b j₃, b j₂, b j₁, a i₂, a i₃]
  have hnd := nodup_3_3 A hp (perm_nodup_triple ha_nd hi12 hi13 hi23)
    (perm_nodup_triple hb_nd hj23.symm hj13.symm hj12.symm)
    (ha i₁) (ha i₂) (ha i₃) (hbA j₃) (hbA j₂) (hbA j₁)
  refine refute_neg2_pos2 hr hS h11 h12 h33 h23 hnd
    ⟨zie (hab i₁ j₁), nie (hbi.ne hj13.symm) (hbA j₃), nie (hbi.ne hj12.symm) (hbA j₂),
      mem_insert_self _ _, mie (hai.ne hi12.symm) (ha i₂), mie (hai.ne hi13.symm) (ha i₃)⟩
    ⟨zie (hab i₁ j₂), nie (hbi.ne hj23.symm) (hbA j₃), mem_insert_self _ _,
      nie (hbi.ne hj12) (hbA j₁), mie (hai.ne hi12.symm) (ha i₂), mie (hai.ne hi13.symm) (ha i₃)⟩
    ⟨mie (hai.ne hi13) (ha i₁), mem_insert_self _ _, nie (hbi.ne hj23) (hbA j₂),
      nie (hbi.ne hj13) (hbA j₁), mie (hai.ne hi23) (ha i₂), zie (hab i₃ j₃)⟩
    ⟨mie (hai.ne hi12) (ha i₁), mem_insert_self _ _, nie (hbi.ne hj23) (hbA j₂),
      nie (hbi.ne hj13) (hbA j₁), zie (hab i₂ j₃), mie (hai.ne hi23.symm) (ha i₃)⟩

private lemma isPartner_of_cross {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (h10 : insert (b 1) (A.erase (a 0)) ∈ splitVertexSet r S) :
    IsPartner r S A (insert (b 2) (A.erase (a 2))) := by
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun i ↦ (a_mem_of_w hin i).1; have hbA := b_notMem hout
  have hbX := b_memX hout; have hab := a_ne_b hin hout
  have hrow : ∀ j : Fin 3, j ≠ 2 → insert (b j) (A.erase (a 2)) ∉ splitVertexSet r S := by
    intro j hj hmem
    fin_cases j
    · exact refute_path2_cross hr hS ha_nd hb_nd hin hout (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (hdiag 2) hmem (hdiag 1) h10
    · have hp : ([a 0, a 1, a 2] ++ [b 2, b 0, b 1]).Perm [b 2, b 0, b 1, a 0, a 1, a 2] := by
        simpa using (by decide : ([3, 4, 5, 0, 1, 2] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
          ![b 2, b 0, b 1, a 0, a 1, a 2]
      have hnd := nodup_3_3 A hp ha_nd (perm_nodup_triple hb_nd (by decide) (by decide) (by decide))
        (ha 0) (ha 1) (ha 2) (hbA 2) (hbA 0) (hbA 1)
      refine refute_neg4 hr hS hA h10 (hdiag 1) hmem (hbX 2) (hbX 0) hnd
        ⟨hbA 2, hbA 0, hbA 1, ha 0, ha 1, ha 2⟩
        ⟨nie (hbi.ne (by decide)) (hbA 2), nie (hbi.ne (by decide)) (hbA 0),
          mem_insert_self _ _, zie (hab 0 1), mie (hai.ne (by decide)) (ha 1),
          mie (hai.ne (by decide)) (ha 2)⟩
        ⟨nie (hbi.ne (by decide)) (hbA 2), nie (hbi.ne (by decide)) (hbA 0),
          mem_insert_self _ _, mie (hai.ne (by decide)) (ha 0), zie (hab 1 1),
          mie (hai.ne (by decide)) (ha 2)⟩
        ⟨nie (hbi.ne (by decide)) (hbA 2), nie (hbi.ne (by decide)) (hbA 0),
          mem_insert_self _ _, mie (hai.ne (by decide)) (ha 0), mie (hai.ne (by decide)) (ha 1),
          zie (hab 2 1)⟩
    · contradiction
  have hcol : ∀ j : Fin 3, j ≠ 2 → insert (b 2) (A.erase (a j)) ∉ splitVertexSet r S := by
    intro j hj hmem
    fin_cases j
    · have hnd := nodup_3_3 A (List.Perm.refl _)
        (perm_nodup_triple ha_nd (by decide) (by decide) (by decide)) hb_nd
        (ha 1) (ha 2) (ha 0) (hbA 0) (hbA 1) (hbA 2)
      refine refute_pos4 hr hS hA (hdiag 0) h10 hmem hnd
        ⟨ha 1, ha 2, ha 0, hbA 0, hbA 1, hbA 2⟩
        ⟨mie (hai.ne (by decide)) (ha 1), mie (hai.ne (by decide)) (ha 2), zie (hab 0 0),
          mem_insert_self _ _, nie (hbi.ne (by decide)) (hbA 1), nie (hbi.ne (by decide)) (hbA 2)⟩
        ⟨mie (hai.ne (by decide)) (ha 1), mie (hai.ne (by decide)) (ha 2), zie (hab 0 1),
          nie (hbi.ne (by decide)) (hbA 0), mem_insert_self _ _, nie (hbi.ne (by decide)) (hbA 2)⟩
        ⟨mie (hai.ne (by decide)) (ha 1), mie (hai.ne (by decide)) (ha 2), zie (hab 0 2),
          nie (hbi.ne (by decide)) (hbA 0), nie (hbi.ne (by decide)) (hbA 1), mem_insert_self _ _⟩
    · exact refute_path2_cross hr hS ha_nd hb_nd hin hout (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (hdiag 0) h10 hmem (hdiag 2)
    · contradiction
  exact IsPartner.exists_witness_with_pair hA ha_nd hb_nd hin hout hdiag 2 hrow hcol

/-- Case 1 of Lemma 4: if `4 ≤ #A` and at least one cross-pair
`insert (b j) (A.erase (a i))` (`i ≠ j`) belongs to `splitVertexSet r S`, then `A` has a partner
of degree at most `4`. -/
theorem exists_partner_deg_le_four_of_not_all_partners {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (hcross : ∃ i j : Fin 3, i ≠ j ∧ insert (b j) (A.erase (a i)) ∈ splitVertexSet r S) :
    ∃ A', IsPartner r S A A' ∧ deg r S A' ≤ 4 := by
  rcases hcross with ⟨i, j, hij, hmem⟩
  obtain ⟨k, hik, hjk⟩ := fin3_third_of_ne hij
  let a' : Fin 3 → α := ![a i, a j, a k]; let b' : Fin 3 → α := ![b i, b j, b k]
  have ha'_nd := perm_nodup_triple ha_nd hij hik hjk
  have hb'_nd := perm_nodup_triple hb_nd hij hik hjk
  have hin' : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a' 0, a' 1, a' 2} :=
    hin.trans (perm_triple_finset hij hik hjk).symm
  have hout' : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) =
      {b' 0, b' 1, b' 2} := hout.trans (perm_triple_finset hij hik hjk).symm
  have hdiag' : ∀ m : Fin 3, insert (b' m) (A.erase (a' m)) ∈ splitVertexSet r S :=
    fun m ↦ by fin_cases m <;> exact hdiag _
  have hout2 := case1_outDeg_le_two hr hS hA ha'_nd hb'_nd hin' hout' hdiag' hmem
  have hin2 := case1_inDeg_le_two hr hS hA h4 ha'_nd hb'_nd hin' hout' hdiag' hmem
  exact ⟨insert (b' 2) (A.erase (a' 2)),
    isPartner_of_cross hr hS hA ha'_nd hb'_nd hin' hout' hdiag' hmem,
    by rw [deg_def]; omega⟩

end CaseOne

section CaseTwo

variable {α : Type*} [DecidableEq α]

private lemma l261_not_both_out {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h5 : #A ≤ #X - 5)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi_out : insert (b k) (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S)
    (hj_out : insert (b k) (insert (b j) (A.erase (a j))) ∈ splitVertexSet r S) : False := by
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hai := inj_of_nodup_triple ha_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  have hle : ∀ (s : Finset α) (x : α), #s - 1 ≤ #(s.erase x) := fun s x ↦ by
    by_cases hx : x ∈ s
    · rw [card_erase_of_mem hx]
    · rw [erase_eq_of_notMem hx]; omega
  have hApos : 0 < #A := card_pos.mpr ⟨a 0, ha 0⟩
  have h2 : 2 ≤ #((((X \ A).erase (b 0)).erase (b 1)).erase (b 2)) := by
    have := hle (X \ A) (b 0); have := hle ((X \ A).erase (b 0)) (b 1)
    have := hle (((X \ A).erase (b 0)).erase (b 1)) (b 2); have := card_sdiff_of_subset hAX; omega
  obtain ⟨x₁, x₂, hx₁, hx₂, hx12⟩ := exists_two_of_two_le_card h2
  have hx_prop : ∀ x ∈ (((X \ A).erase (b 0)).erase (b 1)).erase (b 2),
      x ∈ X ∧ x ∉ A ∧ ∀ m : Fin 3, x ≠ b m := fun x hx ↦ by
    rcases mem_erase.mp hx with ⟨_, hx'⟩; rcases mem_erase.mp hx' with ⟨_, hx''⟩
    rcases mem_erase.mp hx'' with ⟨_, hxXA⟩; rcases mem_sdiff.mp hxXA with ⟨hxX, hxA⟩
    exact ⟨hxX, hxA, fun m ↦ by fin_cases m <;> assumption⟩
  obtain ⟨hx1X, hx1A, hx1b⟩ := hx_prop x₁ hx₁; obtain ⟨hx2X, hx2A, hx2b⟩ := hx_prop x₂ hx₂
  have hp : ([a k, a j, a i] ++ [x₁, x₂, b k]).Perm [x₁, x₂, b k, a k, a j, a i] := by
    simpa using (by decide : ([3, 4, 5, 0, 1, 2] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
      ![x₁, x₂, b k, a k, a j, a i]
  have hnd := nodup_3_3 A hp (perm_nodup_triple ha_nd hjk.symm hik.symm hij.symm)
    (nodup_triple_iff.mpr ⟨⟨hx12, hx1b k⟩, hx2b k⟩) (ha k) (ha j) (ha i) hx1A hx2A (hbA k)
  refine refute_neg4 hr hS hA (hdiag k) hj_out hi_out hx1X hx2X hnd
    ⟨hx1A, hx2A, hbA k, ha k, ha j, ha i⟩
    ⟨nie (hx1b k) hx1A, nie (hx2b k) hx2A, mem_insert_self _ _,
      zie (hab k k), mie (hai.ne hjk) (ha j), mie (hai.ne hik) (ha i)⟩
    ⟨niie (hx1b k) (hx1b j) hx1A, niie (hx2b k) (hx2b j) hx2A, mem_insert_self _ _,
      miie (hai.ne hjk.symm) (ha k), ziie (hab j k) (hab j j), miie (hai.ne hij) (ha i)⟩
    ⟨niie (hx1b k) (hx1b i) hx1A, niie (hx2b k) (hx2b i) hx2A, mem_insert_self _ _,
      miie (hai.ne hik.symm) (ha k), miie (hai.ne hij.symm) (ha j), ziie (hab i k) (hab i i)⟩

private lemma step3_erase_notMem {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {c₁ c₂ : α} (hc12 : c₁ ≠ c₂) (hc₁s : c₁ ∈ X.erase r \ A) (hc₂s : c₂ ∈ X.erase r \ A)
    (hc1bi : c₁ ≠ b i) (hc2bi : c₂ ≠ b i) (hc1bk : c₁ ≠ b k) (hc2bk : c₂ ≠ b k)
    (hc₁V : insert c₁ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S)
    (hc₂V : insert c₂ (insert (b i) (A.erase (a i))) ∈ splitVertexSet r S) :
    (insert (b k) (A.erase (a k))).erase (a i) ∉ splitVertexSet r S := by
  intro her
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  rcases mem_sdiff.mp hc₁s with ⟨_, hc1A⟩; rcases mem_sdiff.mp hc₂s with ⟨_, hc2A⟩
  obtain ⟨a₃, ha₃A, ha3j, ha3i, ha3k⟩ := exists_fourth_mem h4 (a j) (a i) (a k)
  have hnd := nodup_3_3 A (List.Perm.refl _)
    (nodup_triple_iff.mpr ⟨⟨ha3j.symm, hai.ne hij.symm⟩, ha3i⟩)
    (nodup_triple_iff.mpr ⟨⟨hc12, hc1bk⟩, hc2bk⟩) (ha j) ha₃A (ha i) hc1A hc2A (hbA k)
  refine refute_pos4 hr hS hA hc₁V hc₂V her hnd
    ⟨ha j, ha₃A, ha i, hc1A, hc2A, hbA k⟩
    ⟨miie (hai.ne hij.symm) (ha j), miie ha3i ha₃A, ziie (a_ne_notMem (ha i) hc1A) (hab i i),
      mem_insert_self _ _, niie hc12.symm hc2bi hc2A,
      niie hc1bk.symm (hbi.ne hik.symm) (hbA k)⟩
    ⟨miie (hai.ne hij.symm) (ha j), miie ha3i ha₃A, ziie (a_ne_notMem (ha i) hc2A) (hab i i),
      niie hc12 hc1bi hc1A, mem_insert_self _ _,
      niie hc2bk.symm (hbi.ne hik.symm) (hbA k)⟩
    ⟨meie (hai.ne hij.symm) (hai.ne hjk) (ha j), meie ha3i ha3k ha₃A, notMem_erase _ _,
      neie hc1bk hc1A, neie hc2bk hc2A, me_y (hab i k).symm⟩

private lemma inDeg_le_two_of_two_outDeg_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A) (h5 : #A ≤ #X - 5)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi3 : outDeg r S (insert (b i) (A.erase (a i))) = 3)
    (hj3 : outDeg r S (insert (b j) (A.erase (a j))) = 3) :
    inDeg r S (insert (b k) (A.erase (a k))) ≤ 2 := by
  by_contra hgt
  have hai := inj_of_nodup_triple ha_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout; have hab := a_ne_b hin hout
  obtain ⟨d₁, d₂, hd12, hd₁e, hd₂e, hd₁V, hd₂V⟩ :=
    exists_two_in_of_three_le_inDeg (a_mem_of_w hin k).2 (hbA k) (by omega)
  rcases mem_erase.mp hd₁e with ⟨hd1ak, hd₁A⟩; rcases mem_erase.mp hd₂e with ⟨hd2ak, hd₂A⟩
  have hnot_both : insert (b k) (insert (b i) (A.erase (a i))) ∉ splitVertexSet r S ∨
      insert (b k) (insert (b j) (A.erase (a j))) ∉ splitVertexSet r S := by
    by_contra hboth; push Not at hboth
    exact l261_not_both_out hr hS hA h5 ha_nd hin hout hdiag hij hik hjk hboth.1 hboth.2
  suffices hstep : ∀ {p q : Fin 3}, p ≠ q → p ≠ k → q ≠ k →
      outDeg r S (insert (b p) (A.erase (a p))) = 3 →
      insert (b k) (insert (b p) (A.erase (a p))) ∉ splitVertexSet r S → False by
    rcases hnot_both with hni | hnj
    · exact hstep hij hik hjk hi3 hni
    · exact hstep hij.symm hjk hik hj3 hnj
  intro p q hpq hpk hqk hp3 hnpk
  obtain ⟨c₁, c₂, hc12, hc₁s, hc₂s, hc1bp, hc2bp, hc₁V, hc₂V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout p (by omega)
  rcases mem_sdiff.mp hc₁s with ⟨_, hc1A⟩; rcases mem_sdiff.mp hc₂s with ⟨_, hc2A⟩
  have hc1bk : c₁ ≠ b k := fun h ↦ hnpk (h ▸ hc₁V)
  have hc2bk : c₂ ≠ b k := fun h ↦ hnpk (h ▸ hc₂V)
  have her_not := step3_erase_notMem hr hS hA h4 ha_nd hb_nd hin hout hpq hpk hqk
    hc12 hc₁s hc₂s hc1bp hc2bp hc1bk hc2bk hc₁V hc₂V
  have hd1ap : d₁ ≠ a p := fun h ↦ her_not (h ▸ hd₁V)
  have hd2ap : d₂ ≠ a p := fun h ↦ her_not (h ▸ hd₂V)
  exact refute_in2_out2 hr hS hd₁V hd₂V hc₁V hc₂V
    (nodup_triple_iff.mpr ⟨⟨hd2ap.symm, hd1ap.symm⟩, hd12.symm⟩)
    (nodup_triple_iff.mpr ⟨⟨hc2bk.symm, hc1bk.symm⟩, hc12.symm⟩)
    (ha p) hd₂A hd₁A (hbA k) hc2A hc1A
    ⟨mie (hai.ne hpk) (ha p), mem_insert_self _ _, mie hd2ak hd₂A, nie hc2bk hc2A, nie hc1bk hc1A⟩
    ⟨mie (hai.ne hpk) (ha p), mem_insert_self _ _, mie hd1ak hd₁A, nie hc2bk hc2A, nie hc1bk hc1A⟩
    ⟨ziie (a_ne_notMem (ha p) hc1A) (hab p p),
      niie hc1bk.symm ((inj_of_nodup_triple hb_nd).ne hpk.symm) (hbA k),
      miie hd2ap hd₂A, miie hd1ap hd₁A, niie hc12.symm hc2bp hc2A, mem_insert_self _ _⟩
    ⟨ziie (a_ne_notMem (ha p) hc2A) (hab p p),
      niie hc2bk.symm ((inj_of_nodup_triple hb_nd).ne hpk.symm) (hbA k),
      miie hd2ap hd₂A, miie hd1ap hd₁A, mem_insert_self _ _, niie hc12 hc1bp hc1A⟩

private lemma exists_partner_good_of_aligned {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (hno_cross : ∀ i j : Fin 3, i ≠ j → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    (hout0 : outDeg r S (insert (b 0) (A.erase (a 0))) = 3)
    (hin0 : inDeg r S (insert (b 0) (A.erase (a 0))) = 2)
    (hout1 : outDeg r S (insert (b 1) (A.erase (a 1))) = 3)
    (hb2_not : insert (b 2) (insert (b 0) (A.erase (a 0))) ∉ splitVertexSet r S)
    (hb0_not : insert (b 0) (insert (b 1) (A.erase (a 1))) ∉ splitVertexSet r S) :
    ∃ c ∈ X.erase r \ insert (b 0) (A.erase (a 0)),
      insert c (insert (b 0) (A.erase (a 0))) ∈ splitVertexSet r S ∧
      inDeg r S (insert c (insert (b 0) (A.erase (a 0)))) = 1 := by
  have hAX := subset_of_mem_splitVertexSet hr hA
  have hrA := notMem_of_mem_splitVertexSet hr hA
  have hai := inj_of_nodup_triple ha_nd; have hbi := inj_of_nodup_triple hb_nd
  have ha := fun m ↦ (a_mem_of_w hin m).1; have hbA := b_notMem hout
  have hbX := b_memX hout; have hab := a_ne_b hin hout
  let P₀ := insert (b 0) (A.erase (a 0))
  let P₁ := insert (b 1) (A.erase (a 1))
  let P₂ := insert (b 2) (A.erase (a 2))
  obtain ⟨c₀1, c₀2, hc012, hc₀1s, hc₀2s, hc01b0, hc02b0, hc₀1V, hc₀2V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout 0 (by omega)
  obtain ⟨c₁1, c₁2, hc112, hc₁1s, hc₁2s, hc11b1, hc12b1, hc₁1V, hc₁2V⟩ :=
    exists_two_out_of_three_le_outDeg hr hA hin hout 1 (by omega)
  obtain ⟨d₁, hd₁e, hd₁V⟩ :=
    exists_in_of_two_le_inDeg (a_mem_of_w hin 0).2 (hbA 0) (by omega)
  rcases mem_erase.mp hd₁e with ⟨hd1a0, hd₁A⟩
  have hc₀1b2 : c₀1 ≠ b 2 := fun h ↦ hb2_not (h ▸ hc₀1V)
  have hc₀2b2 : c₀2 ≠ b 2 := fun h ↦ hb2_not (h ▸ hc₀2V)
  have hc₁1b0 : c₁1 ≠ b 0 := fun h ↦ hb0_not (h ▸ hc₁1V)
  have hc₁2b0 : c₁2 ≠ b 0 := fun h ↦ hb0_not (h ▸ hc₁2V)
  have hstep6 : ¬ (insert c₀1 (P₀.erase d₁) ∈ splitVertexSet r S ∧
      insert c₀2 (P₀.erase d₁) ∈ splitVertexSet r S) := by
    rintro ⟨h61, h62⟩
    rcases mem_sdiff.mp hc₀1s with ⟨_, hc01A⟩; rcases mem_sdiff.mp hc₀2s with ⟨_, hc02A⟩
    by_cases hd1a12 : d₁ = a 1 ∨ d₁ = a 2
    · obtain ⟨a₃, ha₃A, ha30, ha31, ha32⟩ := exists_fourth_mem h4 (a 0) (a 1) (a 2)
      have hsub6 : ∀ k₁ k₂ : Fin 3, k₁ ≠ 0 → k₂ ≠ 0 → k₁ ≠ k₂ → d₁ = a k₁ → False := by
        intro k₁ k₂ hk10 hk20 hk12 rfl
        have ha3k1 : a₃ ≠ a k₁ := by fin_cases k₁ <;> first | contradiction | assumption
        have ha3k2 : a₃ ≠ a k₂ := by fin_cases k₂ <;> first | contradiction | assumption
        have hp : ([a k₂, a₃, a k₁, a 0] ++ [c₀1, c₀2]).Perm [a k₂, a₃, c₀1, c₀2, a k₁, a 0] := by
          simpa using (by decide : ([0, 1, 4, 5, 2, 3] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![a k₂, a₃, c₀1, c₀2, a k₁, a 0]
        have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
          ⟨⟨ha3k2.symm, hai.ne hk12.symm, hai.ne hk20⟩, ⟨ha3k1, ha30⟩, hai.ne hk10⟩)
          hc012 (ha k₂) ha₃A (ha k₁) (ha 0) hc01A hc02A
        refine refute_pos4 hr hS h61 h62 (a_mem_of_w hin 0).2 (a_mem_of_w hin k₁).2 hnd
          ⟨meie_i (hai.ne hk12.symm) (hai.ne hk20) (ha k₂), meie_i ha3k1 ha30 ha₃A,
            mem_insert_self _ _, nieie hc012.symm hc02b0 hc02A,
            wieie (a_ne_notMem (ha k₁) hc01A), zieie (a_ne_notMem (ha 0) hc01A) (hab 0 0)⟩
          ⟨meie_i (hai.ne hk12.symm) (hai.ne hk20) (ha k₂), meie_i ha3k1 ha30 ha₃A,
            nieie hc012 hc01b0 hc01A, mem_insert_self _ _,
            wieie (a_ne_notMem (ha k₁) hc02A), zieie (a_ne_notMem (ha 0) hc02A) (hab 0 0)⟩
          ⟨mem_erase.mpr ⟨hai.ne hk20, ha k₂⟩, mem_erase.mpr ⟨ha30, ha₃A⟩,
            fun h ↦ hc01A (mem_of_mem_erase h), fun h ↦ hc02A (mem_of_mem_erase h),
            mem_erase.mpr ⟨hai.ne hk10, ha k₁⟩, notMem_erase _ _⟩
          ⟨mem_erase.mpr ⟨hai.ne hk12.symm, ha k₂⟩, mem_erase.mpr ⟨ha3k1, ha₃A⟩,
            fun h ↦ hc01A (mem_of_mem_erase h), fun h ↦ hc02A (mem_of_mem_erase h),
            notMem_erase _ _, mem_erase.mpr ⟨(hai.ne hk10).symm, ha 0⟩⟩
      rcases hd1a12 with h | h
      · exact hsub6 1 2 (by decide) (by decide) (by decide) h
      · exact hsub6 2 1 (by decide) (by decide) (by decide) h
    · push Not at hd1a12
      have hp : ([a 0, d₁, a 2, a 1] ++ [c₀2, c₀1]).Perm [a 0, d₁, c₀2, c₀1, a 2, a 1] := by
        simpa using (by decide : ([0, 1, 4, 5, 2, 3] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
          ![a 0, d₁, c₀2, c₀1, a 2, a 1]
      have hnd := nodup_4_2 A hp (nodup_quad_iff.mpr
        ⟨⟨hd1a0.symm, hai.ne (by decide), hai.ne (by decide)⟩,
          ⟨hd1a12.2, hd1a12.1⟩, hai.ne (by decide)⟩)
        hc012.symm (ha 0) hd₁A (ha 2) (ha 1) hc02A hc01A
      refine refute_neg2_pos2 hr hS h61 h62 (a_mem_of_w hin 1).2 (a_mem_of_w hin 2).2 hnd
        ⟨zieie (a_ne_notMem (ha 0) hc01A) (hab 0 0), wieie (a_ne_notMem hd₁A hc01A),
          nieie hc012.symm hc02b0 hc02A, mem_insert_self _ _,
          meie_i hd1a12.2.symm (hai.ne (by decide)) (ha 2),
          meie_i hd1a12.1.symm (hai.ne (by decide)) (ha 1)⟩
        ⟨zieie (a_ne_notMem (ha 0) hc02A) (hab 0 0), wieie (a_ne_notMem hd₁A hc02A),
          mem_insert_self _ _, nieie hc012 hc01b0 hc01A,
          meie_i hd1a12.2.symm (hai.ne (by decide)) (ha 2),
          meie_i hd1a12.1.symm (hai.ne (by decide)) (ha 1)⟩
        ⟨mem_erase.mpr ⟨hai.ne (by decide), ha 0⟩, mem_erase.mpr ⟨hd1a12.1, hd₁A⟩,
          fun h ↦ hc02A (mem_of_mem_erase h), fun h ↦ hc01A (mem_of_mem_erase h),
          mem_erase.mpr ⟨hai.ne (by decide), ha 2⟩, notMem_erase _ _⟩
        ⟨mem_erase.mpr ⟨hai.ne (by decide), ha 0⟩, mem_erase.mpr ⟨hd1a12.2, hd₁A⟩,
          fun h ↦ hc02A (mem_of_mem_erase h), fun h ↦ hc01A (mem_of_mem_erase h),
          notMem_erase _ _, mem_erase.mpr ⟨hai.ne (by decide), ha 1⟩⟩
  obtain ⟨c₀₁, c₀₂, hc0_ne, hc₀₁s, hc₀₂s, hc01b0, hc02b0, hc₀₁b2, hc₀₂b2, hc₀₁V, hc₀₂V, hnot6⟩ :
      ∃ c₀₁ c₀₂ : α, c₀₁ ≠ c₀₂ ∧ c₀₁ ∈ X.erase r \ A ∧ c₀₂ ∈ X.erase r \ A ∧
        c₀₁ ≠ b 0 ∧ c₀₂ ≠ b 0 ∧ c₀₁ ≠ b 2 ∧ c₀₂ ≠ b 2 ∧
        insert c₀₁ P₀ ∈ splitVertexSet r S ∧ insert c₀₂ P₀ ∈ splitVertexSet r S ∧
        insert c₀₂ (P₀.erase d₁) ∉ splitVertexSet r S := by
    by_cases h62 : insert c₀2 (P₀.erase d₁) ∈ splitVertexSet r S
    · exact ⟨c₀2, c₀1, hc012.symm, hc₀2s, hc₀1s, hc02b0, hc01b0, hc₀2b2, hc₀1b2,
        hc₀2V, hc₀1V, fun h61 ↦ hstep6 ⟨h61, h62⟩⟩
    · exact ⟨c₀1, c₀2, hc012, hc₀1s, hc₀2s, hc01b0, hc02b0, hc₀1b2, hc₀2b2, hc₀1V, hc₀2V, h62⟩
  rcases mem_sdiff.mp hc₀₁s with ⟨_, hc01A⟩; rcases mem_sdiff.mp hc₀₂s with ⟨hc₀₂X, hc02A⟩
  rcases mem_sdiff.mp hc₁1s with ⟨_, hc11A⟩; rcases mem_sdiff.mp hc₁2s with ⟨_, hc12A⟩
  have hstep7 : c₀₂ ≠ c₁1 ∧ c₀₂ ≠ c₁2 := by
    by_contra h7
    have h7' : c₀₂ = c₁1 ∨ c₀₂ = c₁2 := by tauto
    obtain ⟨c₁₂, hc1_ne, hc12A, hc02b1, hc12b1, hc12b0, hP1c02, hc₁₂V⟩ :
        ∃ c₁₂ : α, c₀₂ ≠ c₁₂ ∧ c₁₂ ∉ A ∧ c₀₂ ≠ b 1 ∧ c₁₂ ≠ b 1 ∧ c₁₂ ≠ b 0 ∧
          insert c₀₂ P₁ ∈ splitVertexSet r S ∧ insert c₁₂ P₁ ∈ splitVertexSet r S := by
      rcases h7' with rfl | rfl
      · exact ⟨c₁2, hc112, hc12A, hc11b1, hc12b1, hc₁2b0, hc₁1V, hc₁2V⟩
      · exact ⟨c₁1, hc112.symm, hc11A, hc12b1, hc11b1, hc₁1b0, hc₁2V, hc₁1V⟩
    by_cases hc12b2 : c₁₂ = b 2
    · by_cases hc01b1 : c₀₁ = b 1
      · have hP0b1 : insert (b 1) P₀ ∈ splitVertexSet r S := hc01b1 ▸ hc₀₁V
        have hp' : ([a 1, a 0] ++ [b 0, c₀₂, r, b 1]).Perm [a 1, b 0, c₀₂, r, a 0, b 1] := by
          simpa using (by decide : ([0, 4, 1, 2, 3, 5] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![a 1, b 0, c₀₂, r, a 0, b 1]
        have hnd := nodup_2_4 A hp' (hai.ne (by decide : (1 : Fin 3) ≠ 0))
          (nodup_quad_iff.mpr ⟨⟨hc02b0.symm, b_ne_r hout 0, hbi.ne (by decide)⟩,
            ⟨(mem_erase.mp hc₀₂X).1, hc02b1⟩, (b_ne_r hout 1).symm⟩)
          (ha 1) (ha 0) (hbA 0) hc02A hrA (hbA 1)
        have hnr : ∀ V ∈ splitVertexSet r S, r ∉ V := fun V hV ↦ notMem_of_mem_splitVertexSet hr hV
        refine not_four_vertices_of_mem_iff hr hS hc₀₂V hP1c02
          (b_mem_of_w hout 0).2 hP0b1 (hAX (ha 1)) (hbX 0) (erase_subset r X hc₀₂X) hr
          (hAX (ha 0)) (hbX 1) hnd
          (Or.inl (mem_six_pos₁ (miie (hai.ne (by decide)) (ha 1))
            (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
            (hnr _ hc₀₂V) (ziie (a_ne_notMem (ha 0) hc02A) (hab 0 0))
            (niie hc02b1.symm (hbi.ne (by decide)) (hbA 1))))
          (Or.inr (mem_six_neg₂ (ziie (a_ne_notMem (ha 1) hc02A) (hab 1 1))
            (niie hc02b0.symm (hbi.ne (by decide)) (hbA 0)) (mem_insert_self _ _)
            (hnr _ hP1c02) (miie (hai.ne (by decide)) (ha 0))
            (mem_insert_of_mem (mem_insert_self _ _))))
          (Or.inl (mem_six_pos₃ (mem_insert_of_mem (ha 1)) (mem_insert_self _ _)
            (ni hc02b0 hc02A) (hnr _ (b_mem_of_w hout 0).2) (mem_insert_of_mem (ha 0))
            (ni (hbi.ne (by decide : (1 : Fin 3) ≠ 0)) (hbA 1))))
          (Or.inl (mem_six_pos₄ (miie (hai.ne (by decide)) (ha 1))
            (mem_insert_of_mem (mem_insert_self _ _))
            (niie hc02b1 hc02b0 hc02A) (hnr _ hP0b1)
            (ziie (hab 0 1) (hab 0 0)) (mem_insert_self _ _)))
      · have hP1b2 : insert (b 2) P₁ ∈ splitVertexSet r S := hc12b2 ▸ hc₁₂V
        have hp : ([a 0, a 1, a 2] ++ [b 2, c₀₁, c₀₂]).Perm [a 0, b 2, c₀₁, c₀₂, a 1, a 2] := by
          simpa using (by decide : ([0, 4, 5, 1, 2, 3] : List (Fin 6)).Perm
            [0, 1, 2, 3, 4, 5]).map ![a 0, b 2, c₀₁, c₀₂, a 1, a 2]
        have hnd := nodup_3_3 A hp ha_nd (nodup_triple_iff.mpr ⟨⟨hc₀₁b2.symm, hc₀₂b2.symm⟩, hc0_ne⟩)
          (ha 0) (ha 1) (ha 2) (hbA 2) hc01A hc02A
        refine refute_neg2_pos2 hr hS hc₀₂V hc₀₁V (hdiag 2) hP1b2 hnd
          ⟨ziie (a_ne_notMem (ha 0) hc02A) (hab 0 0),
            niie hc₀₂b2.symm (hbi.ne (by decide)) (hbA 2), niie hc0_ne hc01b0 hc01A,
            mem_insert_self _ _, miie (hai.ne (by decide)) (ha 1),
            miie (hai.ne (by decide)) (ha 2)⟩
          ⟨ziie (a_ne_notMem (ha 0) hc01A) (hab 0 0),
            niie hc₀₁b2.symm (hbi.ne (by decide)) (hbA 2), mem_insert_self _ _,
            niie hc0_ne.symm hc02b0 hc02A, miie (hai.ne (by decide)) (ha 1),
            miie (hai.ne (by decide)) (ha 2)⟩
          ⟨mie (hai.ne (by decide)) (ha 0), mem_insert_self _ _, nie hc₀₁b2 hc01A,
            nie hc₀₂b2 hc02A, mie (hai.ne (by decide)) (ha 1), zie (hab 2 2)⟩
          ⟨miie (hai.ne (by decide)) (ha 0), mem_insert_self _ _, niie hc₀₁b2 hc01b1 hc01A,
            niie hc₀₂b2 hc02b1 hc02A, ziie (hab 1 2) (hab 1 1),
            miie (hai.ne (by decide)) (ha 2)⟩
    · have hnd := nodup_2_4 A (List.Perm.refl _) (hai.ne (by decide : (0 : Fin 3) ≠ 2))
        (nodup_quad_iff.mpr ⟨⟨hc1_ne, hc02b0, hc₀₂b2⟩, ⟨hc12b0, hc12b2⟩, hbi.ne (by decide)⟩)
        (ha 0) (ha 2) hc02A hc12A (hbA 0) (hbA 2)
      refine refute_pos4 hr hS hP1c02 hc₁₂V (b_mem_of_w hout 0).2 (b_mem_of_w hout 2).2 hnd
        ⟨miie (hai.ne (by decide)) (ha 0), miie (hai.ne (by decide)) (ha 2),
          mem_insert_self _ _, niie hc1_ne.symm hc12b1 hc12A,
          niie hc02b0.symm (hbi.ne (by decide)) (hbA 0),
          niie hc₀₂b2.symm (hbi.ne (by decide)) (hbA 2)⟩
        ⟨miie (hai.ne (by decide)) (ha 0), miie (hai.ne (by decide)) (ha 2),
          niie hc1_ne hc02b1 hc02A, mem_insert_self _ _,
          niie hc12b0.symm (hbi.ne (by decide)) (hbA 0),
          niie (Ne.symm hc12b2) (hbi.ne (by decide)) (hbA 2)⟩
        ⟨mem_insert_of_mem (ha 0), mem_insert_of_mem (ha 2),
          ni hc02b0 hc02A, ni hc12b0 hc12A, mem_insert_self _ _,
          ni (hbi.ne (by decide : (2 : Fin 3) ≠ 0)) (hbA 2)⟩
        ⟨mem_insert_of_mem (ha 0), mem_insert_of_mem (ha 2),
          ni hc₀₂b2 hc02A, ni hc12b2 hc12A,
          ni (hbi.ne (by decide : (0 : Fin 3) ≠ 2)) (hbA 0), mem_insert_self _ _⟩
  let Q := insert c₀₂ P₀
  have hc₀₂P₀ : c₀₂ ∉ P₀ := fun h ↦ hc02A (mem_of_mem_erase ((mem_insert.mp h).resolve_left hc02b0))
  refine ⟨c₀₂, mem_sdiff.mpr ⟨hc₀₂X, hc₀₂P₀⟩, hc₀₂V, ?_⟩
  by_contra hin_ne
  let FQ := Q.filter (fun x ↦ Q.erase x ∈ splitVertexSet r S)
  have hc₀₂FQ : c₀₂ ∈ FQ :=
    mem_filter.mpr ⟨mem_insert_self _ _, by simpa [Q, erase_insert hc₀₂P₀] using hdiag 0⟩
  have hQ1 : 1 ≤ inDeg r S Q := by rw [inDeg_def]; exact card_pos.mpr ⟨c₀₂, hc₀₂FQ⟩
  have hQ_ne : inDeg r S Q ≠ 1 := hin_ne
  have hFQ2 : 2 ≤ #FQ := by dsimp only [FQ]; rw [← inDeg_def]; omega
  rcases card_pos.mp (by rw [card_erase_of_mem hc₀₂FQ]; omega : 0 < #(FQ.erase c₀₂)) with ⟨f, hf⟩
  rcases mem_erase.mp hf with ⟨hfc, hfFQ⟩
  rcases mem_filter.mp hfFQ with ⟨hfQ, hfV⟩
  have hfP₀ : f ∈ P₀ := (mem_insert.mp hfQ).resolve_left hfc
  have hfd1 : f ≠ d₁ := fun h ↦ hnot6 <| by
    have hd1c : d₁ ≠ c₀₂ := a_ne_notMem hd₁A hc02A
    have hQd1 : Q.erase d₁ = insert c₀₂ (P₀.erase d₁) := erase_insert_of_ne hd1c.symm
    exact hQd1 ▸ h ▸ hfV
  have hfb0 : f ≠ b 0 := by
    rintro rfl
    have hAer : insert c₀₂ (A.erase (a 0)) ∈ splitVertexSet r S := by
      simpa [Q, P₀, erase_insert_of_ne hc02b0,
        erase_insert (fun h ↦ hbA 0 (mem_of_mem_erase h))] using hfV
    have hc02b1 : c₀₂ ≠ b 1 := fun h ↦ hno_cross 0 1 (by decide) (h ▸ hAer)
    have hnd := nodup_2_4 A (List.Perm.refl _) (hai.ne (by decide : (1 : Fin 3) ≠ 2))
      (nodup_quad_iff.mpr ⟨⟨hc02b0, hc02b1, hc₀₂b2⟩,
        ⟨hbi.ne (by decide), hbi.ne (by decide)⟩, hbi.ne (by decide)⟩)
      (ha 1) (ha 2) hc02A (hbA 0) (hbA 1) (hbA 2)
    refine refute_pos4 hr hS hAer (b_mem_of_w hout 0).2
      (b_mem_of_w hout 1).2 (b_mem_of_w hout 2).2 hnd
      ⟨mie (hai.ne (by decide)) (ha 1), mie (hai.ne (by decide)) (ha 2),
        mem_insert_self _ _, nie hc02b0.symm (hbA 0),
        nie hc02b1.symm (hbA 1), nie hc₀₂b2.symm (hbA 2)⟩
      ⟨mem_insert_of_mem (ha 1), mem_insert_of_mem (ha 2),
        ni hc02b0 hc02A, mem_insert_self _ _,
        ni (hbi.ne (by decide : (1 : Fin 3) ≠ 0)) (hbA 1),
        ni (hbi.ne (by decide : (2 : Fin 3) ≠ 0)) (hbA 2)⟩
      ⟨mem_insert_of_mem (ha 1), mem_insert_of_mem (ha 2),
        ni hc02b1 hc02A, ni (hbi.ne (by decide : (0 : Fin 3) ≠ 1)) (hbA 0),
        mem_insert_self _ _, ni (hbi.ne (by decide : (2 : Fin 3) ≠ 1)) (hbA 2)⟩
      ⟨mem_insert_of_mem (ha 1), mem_insert_of_mem (ha 2),
        ni hc₀₂b2 hc02A, ni (hbi.ne (by decide : (0 : Fin 3) ≠ 2)) (hbA 0),
        ni (hbi.ne (by decide : (1 : Fin 3) ≠ 2)) (hbA 1), mem_insert_self _ _⟩
  rcases mem_erase.mp ((mem_insert.mp hfP₀).resolve_left hfb0) with ⟨hfa0, hfA⟩
  have hstep9 : ∀ S₄ ∈ splitVertexSet r S,
      (∀ x ∈ A, x ≠ a 0 → x ≠ a 1 → x ∈ S₄) →
      c₁1 ∉ S₄ → c₁2 ∉ S₄ → a 1 ∉ S₄ → b 0 ∈ S₄ → False := by
    intro S₄ hS₄ hS₄A hS₄c1 hS₄c2 hS₄a1 hS₄b0
    obtain ⟨a₃, ha₃A, ha30, ha31, ha32⟩ := exists_fourth_mem h4 (a 0) (a 1) (a 2)
    have hp : ([a 2, a₃, a 1] ++ [c₁1, c₁2, b 0]).Perm [a 2, a₃, c₁1, c₁2, a 1, b 0] := by
      simpa using (by decide : ([0, 1, 4, 2, 3, 5] : List (Fin 6)).Perm [0, 1, 2, 3, 4, 5]).map
        ![a 2, a₃, c₁1, c₁2, a 1, b 0]
    have hnd := nodup_3_3 A hp
      (nodup_triple_iff.mpr ⟨⟨ha32.symm, hai.ne (by decide)⟩, ha31⟩)
      (nodup_triple_iff.mpr ⟨⟨hc112, hc₁1b0⟩, hc₁2b0⟩) (ha 2) ha₃A (ha 1) hc11A hc12A (hbA 0)
    refine refute_pos4 hr hS hc₁1V hc₁2V (b_mem_of_w hout 1).2 hS₄ hnd
      ⟨miie (hai.ne (by decide)) (ha 2), miie ha31 ha₃A,
        mem_insert_self _ _, niie hc112.symm hc12b1 hc12A,
        ziie (a_ne_notMem (ha 1) hc11A) (hab 1 1),
        niie hc₁1b0.symm (hbi.ne (by decide)) (hbA 0)⟩
      ⟨miie (hai.ne (by decide)) (ha 2), miie ha31 ha₃A,
        niie hc112 hc11b1 hc11A, mem_insert_self _ _,
        ziie (a_ne_notMem (ha 1) hc12A) (hab 1 1),
        niie hc₁2b0.symm (hbi.ne (by decide)) (hbA 0)⟩
      ⟨mem_insert_of_mem (ha 2), mem_insert_of_mem ha₃A,
        ni hc11b1 hc11A, ni hc12b1 hc12A, mem_insert_of_mem (ha 1),
        ni (hbi.ne (by decide : (0 : Fin 3) ≠ 1)) (hbA 0)⟩
      ⟨hS₄A (a 2) (ha 2) (hai.ne (by decide)) (hai.ne (by decide)),
        hS₄A a₃ ha₃A ha30 ha31, hS₄c1, hS₄c2, hS₄a1, hS₄b0⟩
  have ha1d1 : a 1 ≠ d₁ := fun h ↦ hstep9 (P₀.erase (a 1)) (h ▸ hd₁V)
    (fun _ hx hx0 hx1 ↦ meie hx1 hx0 hx) (neie hc₁1b0 hc11A) (neie hc₁2b0 hc12A)
    (notMem_erase _ _) (me_y (hab 1 0).symm)
  have ha1f : a 1 ≠ f := fun h ↦ hstep9 (Q.erase (a 1)) (h ▸ hfV)
    (fun _ hx hx0 hx1 ↦ mem_erase.mpr ⟨hx1, miie hx0 hx⟩)
    (fun h' ↦ niie hstep7.1.symm hc₁1b0 hc11A (mem_of_mem_erase h'))
    (fun h' ↦ niie hstep7.2.symm hc₁2b0 hc12A (mem_of_mem_erase h'))
    (notMem_erase _ _) (mem_erase.mpr ⟨(hab 1 0).symm, mem_insert_of_mem (mem_insert_self _ _)⟩)
  exact refute_in2_out2 hr hS hfV hd₁V hc₁1V hc₁2V
    (nodup_triple_iff.mpr ⟨⟨ha1d1, ha1f⟩, hfd1.symm⟩)
    (nodup_triple_iff.mpr ⟨⟨hc₁2b0.symm, hc₁1b0.symm⟩, hc112.symm⟩)
    (ha 1) hd₁A hfA (hbA 0) hc12A hc11A
    ⟨miie (hai.ne (by decide)) (ha 1), mem_insert_of_mem (mem_insert_self _ _),
      miie hd1a0 hd₁A, niie hstep7.2.symm hc₁2b0 hc12A, niie hstep7.1.symm hc₁1b0 hc11A⟩
    ⟨mie (hai.ne (by decide)) (ha 1), mem_insert_self _ _, mie hfa0 hfA,
      nie hc₁2b0 hc12A, nie hc₁1b0 hc11A⟩
    ⟨ziie (a_ne_notMem (ha 1) hc11A) (hab 1 1), niie hc₁1b0.symm (hbi.ne (by decide)) (hbA 0),
      miie ha1d1.symm hd₁A, miie ha1f.symm hfA, niie hc112.symm hc12b1 hc12A, mem_insert_self _ _⟩
    ⟨ziie (a_ne_notMem (ha 1) hc12A) (hab 1 1), niie hc₁2b0.symm (hbi.ne (by decide)) (hbA 0),
      miie ha1d1.symm hd₁A, miie ha1f.symm hfA, mem_insert_self _ _, niie hc112 hc11b1 hc11A⟩

/-- Case 2 out-degree branch of Lemma 4: if `4 ≤ #A`,
`#A ≤ #X - 5`, no cross-pairs exist, and two distinct partners of `A` have out-degree `3`,
then `A` has a partner either of degree at most `4` or with an out-neighbour of in-degree `1`. -/
theorem exists_partner_good_of_two_outDeg_three {X : Finset α} {r : α} (hr : r ∈ X)
    {S : SplitSystem X} (hS : S.IsTwoWeaklyCompatible)
    {A : Finset α} (hA : A ∈ splitVertexSet r S) (h4 : 4 ≤ #A) (h5 : #A ≤ #X - 5)
    {a b : Fin 3 → α} (ha_nd : [a 0, a 1, a 2].Nodup) (hb_nd : [b 0, b 1, b 2].Nodup)
    (hin : A.filter (fun x ↦ A.erase x ∈ splitVertexSet r S) = {a 0, a 1, a 2})
    (hout : (X.erase r \ A).filter (fun y ↦ insert y A ∈ splitVertexSet r S) = {b 0, b 1, b 2})
    (hdiag : ∀ j : Fin 3, insert (b j) (A.erase (a j)) ∈ splitVertexSet r S)
    (hno_cross : ∀ i j : Fin 3, i ≠ j → insert (b j) (A.erase (a i)) ∉ splitVertexSet r S)
    {i j : Fin 3} (hij : i ≠ j)
    (hi3 : outDeg r S (insert (b i) (A.erase (a i))) = 3)
    (hj3 : outDeg r S (insert (b j) (A.erase (a j))) = 3) :
    ∃ A', IsPartner r S A A' ∧ (deg r S A' ≤ 4 ∨
      ∃ b ∈ X.erase r \ A', insert b A' ∈ splitVertexSet r S ∧ inDeg r S (insert b A') = 1) := by
  let P : Fin 3 → Finset α := fun m ↦ insert (b m) (A.erase (a m))
  have hP : ∀ m : Fin 3, IsPartner r S A (P m) := fun m ↦
    IsPartner.exists_witness_with_pair hA ha_nd hb_nd hin hout hdiag m
      (fun n hnm ↦ hno_cross m n hnm.symm) (fun n hnm ↦ hno_cross n m hnm)
  by_cases hdeg : ∃ m : Fin 3, deg r S (P m) ≤ 4
  · rcases hdeg with ⟨m, hm⟩; exact ⟨P m, hP m, Or.inl hm⟩
  · push Not at hdeg
    have hdeg5 : ∀ m : Fin 3, 5 ≤ deg r S (P m) := fun m ↦ hdeg m
    have hbound : ∀ m : Fin 3, outDeg r S (P m) ≤ 3 ∧ inDeg r S (P m) ≤ 3 := fun m ↦ by
      have hcard := (hP m).card_eq
      exact ⟨outDeg_le_three_of_one_lt_card hr hS (hdiag m) (by omega),
        inDeg_le_three_of_card_lt_sub_one hr hS (hdiag m) (by omega)⟩
    obtain ⟨k, hik, hjk⟩ := fin3_third_of_ne hij
    have hink2 := inDeg_le_two_of_two_outDeg_three hr hS hA h4 h5 ha_nd hb_nd hin hout hdiag
      hij hik hjk hi3 hj3
    have hk3 : outDeg r S (P k) = 3 := by
      have := hdeg5 k; have := (hbound k).1; rw [deg_def] at *; dsimp only [P] at *; omega
    have hini2 := inDeg_le_two_of_two_outDeg_three hr hS hA h4 h5 ha_nd hb_nd hin hout hdiag
      hjk hij.symm hik.symm hj3 hk3
    have hinj2 := inDeg_le_two_of_two_outDeg_three hr hS hA h4 h5 ha_nd hb_nd hin hout hdiag
      hik hij hjk.symm hi3 hk3
    have h32 : ∀ m : Fin 3, outDeg r S (P m) = 3 ∧ inDeg r S (P m) = 2 := fun m ↦ by
      have hm : m = i ∨ m = j ∨ m = k := (by
        decide : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z)
        i j k m hij hik hjk
      have ho : outDeg r S (P m) = 3 := by
        rcases hm with rfl | rfl | rfl <;> first | exact hi3 | exact hj3 | exact hk3
      have hi_le : inDeg r S (P m) ≤ 2 := by
        rcases hm with rfl | rfl | rfl <;> first | exact hini2 | exact hinj2 | exact hink2
      have := hdeg5 m; rw [deg_def] at *; dsimp only [P] at *; exact ⟨ho, by omega⟩
    let R : Fin 3 → Fin 3 → Prop := fun x z ↦ insert (b z) (P x) ∉ splitVertexSet r S
    have hR : ∀ {x y z : Fin 3}, x ≠ y → x ≠ z → y ≠ z → R x z ∨ R y z := by
      intro x y z hxy hxz hyz
      by_contra hboth; dsimp only [R] at hboth; push Not at hboth
      exact l261_not_both_out hr hS hA h5 ha_nd hin hout hdiag hxy hxz hyz hboth.1 hboth.2
    obtain ⟨i₀, i₁, i₂, h01, h02, h12, hR02, hR10⟩ := fin3_cycle_pair
      (hR (by decide : (0 : Fin 3) ≠ 1) (by decide) (by decide))
      (hR (by decide : (1 : Fin 3) ≠ 2) (by decide) (by decide))
      (hR (by decide : (2 : Fin 3) ≠ 0) (by decide) (by decide))
    let a' : Fin 3 → α := ![a i₀, a i₁, a i₂]; let b' : Fin 3 → α := ![b i₀, b i₁, b i₂]
    obtain ⟨c, hc_mem, hcV, hc1⟩ := exists_partner_good_of_aligned hr hS hA h4
      (perm_nodup_triple ha_nd h01 h02 h12 : [a' 0, a' 1, a' 2].Nodup)
      (perm_nodup_triple hb_nd h01 h02 h12 : [b' 0, b' 1, b' 2].Nodup)
      (hin.trans (perm_triple_finset h01 h02 h12).symm : _ = {a' 0, a' 1, a' 2})
      (hout.trans (perm_triple_finset h01 h02 h12).symm : _ = {b' 0, b' 1, b' 2})
      (fun m ↦ by fin_cases m <;> exact hdiag _)
      (fun x y hxy ↦ by
        fin_cases x <;> fin_cases y <;> first
          | contradiction | exact hno_cross i₀ i₁ h01 | exact hno_cross i₀ i₂ h02
          | exact hno_cross i₁ i₀ h01.symm | exact hno_cross i₁ i₂ h12
          | exact hno_cross i₂ i₀ h02.symm | exact hno_cross i₂ i₁ h12.symm)
      (h32 i₀).1 (h32 i₀).2 (h32 i₁).1 hR02 hR10
    exact ⟨P i₀, hP i₀, Or.inr ⟨c, hc_mem, hcV, hc1⟩⟩

end CaseTwo

end

end Papers.arxiv_2608_23275
