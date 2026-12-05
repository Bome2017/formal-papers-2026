module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove

/-!
# Saks–Sós Claw Dominance Lemma (`arXiv:2608.06073`)

The Saks–Sós dominance containment lemma for claws in finite
tournaments, proved via single box-move copy transfers (`Nat.Partition.IsBoxMove`), formalized
from Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.exists_copy_clawDigraph_of_isBoxMove`: root-preserving copy transfer
  along a single box move.
- `Papers.arxiv_2608_06073.exists_copy_clawDigraph_root_eq_of_dominates`: root-preserving copy
  transfer under partition dominance.
- `Papers.arxiv_2608_06073.containsCopy_clawDigraph_of_dominates`: Saks–Sós dominance lemma
  for claws in tournaments.

## Source correspondence

- `final3__2_.tex`:
  - Section 2 (, , lines 84–88):
    `exists_copy_clawDigraph_of_isBoxMove`, `exists_copy_clawDigraph_root_eq_of_dominates`,
    `containsCopy_clawDigraph_of_dominates`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

private theorem sigma_fst_val_eq {L : List ℕ} {p q : Σ i : Fin L.length, Fin L[i]}
    (h : p = q) : p.1.1 = q.1.1 :=
  congrArg (fun x : Σ i : Fin L.length, Fin L[i] ↦ x.1.1) h

private theorem sigma_snd_val_eq {L : List ℕ} {p q : Σ i : Fin L.length, Fin L[i]}
    (h : p = q) : p.2.1 = q.2.1 :=
  congrArg (fun x : Σ i : Fin L.length, Fin L[i] ↦ x.2.1) h

private theorem injective_sigma_eta {L₁ L₂ : List ℕ}
    {φ : (Σ i : Fin L₁.length, Fin L₁[i]) → (Σ i : Fin L₂.length, Fin L₂[i])}
    (hφ : Function.Injective φ) {V : Type*} {f : ClawVertex L₂ → V} (hf : Function.Injective f) :
    Function.Injective fun p : Σ i : Fin L₁.length, Fin L₁[i] ↦ f (some (φ ⟨p.1, p.2⟩)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  exact hφ (Option.some.inj (hf h))

private def dropSecondZeroIdx (x : ℕ) (L : List ℕ) :
    (Σ i : Fin (x :: L).length, Fin (x :: L)[i]) →
      (Σ i : Fin (x :: 0 :: L).length, Fin (x :: 0 :: L)[i])
  | ⟨⟨0, _⟩, j⟩ => ⟨⟨0, by simp⟩, j⟩
  | ⟨⟨k + 1, hk⟩, j⟩ =>
    ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; omega⟩, j⟩

private theorem dropSecondZeroIdx_zero (x : ℕ) (L : List ℕ)
    (hi : 0 < (x :: L).length) (j : Fin ((x :: L)[(⟨0, hi⟩ : Fin (x :: L).length)])) :
    dropSecondZeroIdx x L ⟨⟨0, hi⟩, j⟩ = ⟨⟨0, by simp⟩, j⟩ :=
  rfl

private theorem dropSecondZeroIdx_succ (x : ℕ) (L : List ℕ) (k : ℕ)
    (hk : k + 1 < (x :: L).length) (j : Fin ((x :: L)[(⟨k + 1, hk⟩ : Fin (x :: L).length)])) :
    dropSecondZeroIdx x L ⟨⟨k + 1, hk⟩, j⟩ =
      ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; omega⟩, j⟩ :=
  rfl

private theorem sigma_eq_of_add_eq {L : List ℕ} {a₁ a₂ b₁ b₂ c : ℕ}
    (ha₁ : a₁ < L.length) (ha₂ : a₂ < L.length)
    (j₁ : Fin (L[(⟨a₁, ha₁⟩ : Fin L.length)])) (j₂ : Fin (L[(⟨a₂, ha₂⟩ : Fin L.length)]))
    (h1 : a₁ = b₁ + c) (h2 : a₂ = b₂ + c)
    (h : (⟨⟨a₁, ha₁⟩, j₁⟩ : Σ i : Fin L.length, Fin L[i]) = ⟨⟨a₂, ha₂⟩, j₂⟩) :
    b₁ = b₂ ∧ j₁.1 = j₂.1 := by
  have hb := sigma_fst_val_eq h
  dsimp only at hb
  exact ⟨by omega, sigma_snd_val_eq h⟩

private theorem dropSecondZeroIdx_injective (x : ℕ) (L : List ℕ) :
    Function.Injective (dropSecondZeroIdx x L) := by
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
  rcases i₁ with _ | k₁ <;> rcases i₂ with _ | k₂
  · rw [dropSecondZeroIdx_zero, dropSecondZeroIdx_zero] at h
    have hs := sigma_snd_val_eq h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
  · rw [dropSecondZeroIdx_zero, dropSecondZeroIdx_succ] at h
    have hb := sigma_fst_val_eq h
    simp at hb
  · rw [dropSecondZeroIdx_succ, dropSecondZeroIdx_zero] at h
    have hb := sigma_fst_val_eq h
    simp at hb
  · rw [dropSecondZeroIdx_succ, dropSecondZeroIdx_succ] at h
    obtain ⟨rfl, hj⟩ := sigma_eq_of_add_eq (c := 2) _ _ _ _ rfl rfl h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

private def dropSecondZeroCopy (x : ℕ) (L : List ℕ) :
    (clawOfList (x :: L)).Copy (clawOfList (x :: 0 :: L)) :=
  clawOfListCopyOfBranches none
    (fun i j ↦ some (dropSecondZeroIdx x L ⟨i, j⟩))
    (fun _ _ ↦ Option.some_ne_none _)
    (injective_sigma_eta (dropSecondZeroIdx_injective x L) Function.injective_id)
    (by
      intro i h0
      rcases i with ⟨_ | k, hk⟩
      · rw [dropSecondZeroIdx_zero, clawOfList_adj_none_some]
      · rw [dropSecondZeroIdx_succ, clawOfList_adj_none_some])
    (by
      intro i j hj1
      rcases i with ⟨_ | k, hk⟩
      · rw [dropSecondZeroIdx_zero, dropSecondZeroIdx_zero, clawOfList_adj_some_some]
        exact ⟨rfl, rfl⟩
      · rw [dropSecondZeroIdx_succ, dropSecondZeroIdx_succ, clawOfList_adj_some_some]
        exact ⟨rfl, rfl⟩)

private theorem dropSecondZeroCopy_none (x : ℕ) (L : List ℕ) :
    dropSecondZeroCopy x L none = none :=
  clawOfListCopyOfBranches_none _ _ _ _ _ _

private def boxMoveSpliceIdx {a : ℕ} (b : ℕ) (L : List ℕ) (i₀ : Fin a) :
    (Σ i : Fin ((a + 1) :: b :: L).length, Fin (((a + 1) :: b :: L)[i])) →
      (Σ i : Fin (a :: (b + 1) :: L).length, Fin ((a :: (b + 1) :: L)[i]))
  | ⟨⟨0, _⟩, j⟩ =>
    if hj1 : j.1 ≤ i₀.1 then
      ⟨⟨0, by simp⟩, ⟨j.1, lt_of_le_of_lt hj1 i₀.isLt⟩⟩
    else if j.1 = i₀.1 + 1 then
      ⟨⟨1, by simp⟩, ⟨b, Nat.lt_succ_self b⟩⟩
    else
      ⟨⟨0, by simp⟩, ⟨j.1 - 1, by
        have hjlt : j.1 < a + 1 := by simpa using j.isLt
        simp only [Fin.getElem_fin, List.getElem_cons_zero]
        omega⟩⟩
  | ⟨⟨1, _⟩, j⟩ =>
    ⟨⟨1, by simp⟩, ⟨j.1, Nat.lt_succ_of_lt (by simpa using j.isLt)⟩⟩
  | ⟨⟨k + 2, hk⟩, j⟩ =>
    ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; exact hk⟩, j⟩

private theorem boxMoveSpliceIdx_zero {a : ℕ} (b : ℕ) (L : List ℕ) (i₀ : Fin a)
    (hi : 0 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨0, hi⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveSpliceIdx b L i₀ ⟨⟨0, hi⟩, j⟩ =
      if hj1 : j.1 ≤ i₀.1 then
        ⟨⟨0, by simp⟩, ⟨j.1, lt_of_le_of_lt hj1 i₀.isLt⟩⟩
      else if j.1 = i₀.1 + 1 then
        ⟨⟨1, by simp⟩, ⟨b, Nat.lt_succ_self b⟩⟩
      else
        ⟨⟨0, by simp⟩, ⟨j.1 - 1, by
          have hjlt : j.1 < a + 1 := by simpa using j.isLt
          simp only [Fin.getElem_fin, List.getElem_cons_zero]
          omega⟩⟩ :=
  rfl

private theorem boxMoveSpliceIdx_one {a : ℕ} (b : ℕ) (L : List ℕ) (i₀ : Fin a)
    (hi : 1 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨1, hi⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveSpliceIdx b L i₀ ⟨⟨1, hi⟩, j⟩ =
      ⟨⟨1, by simp⟩, ⟨j.1, Nat.lt_succ_of_lt (by simpa using j.isLt)⟩⟩ :=
  rfl

private theorem boxMoveSpliceIdx_tail {a : ℕ} (b : ℕ) (L : List ℕ) (i₀ : Fin a) (k : ℕ)
    (hk : k + 2 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨k + 2, hk⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveSpliceIdx b L i₀ ⟨⟨k + 2, hk⟩, j⟩ =
      ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; exact hk⟩, j⟩ :=
  rfl

private theorem boxMoveSpliceIdx_injective {a : ℕ} (b : ℕ) (L : List ℕ) (i₀ : Fin a) :
    Function.Injective (boxMoveSpliceIdx b L i₀) := by
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
  rcases i₁ with _ | _ | k₁ <;> rcases i₂ with _ | _ | k₂
  · simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₁ j₂
    rw [boxMoveSpliceIdx_zero, boxMoveSpliceIdx_zero] at h
    split_ifs at h
    · have hs := sigma_snd_val_eq h; dsimp only at hs
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hj : j₁.1 = j₂.1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs
      have hj : j₁.1 = j₂.1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  · simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₁
    simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at j₂
    have hj₂ : j₂.1 < b := j₂.isLt
    rw [boxMoveSpliceIdx_zero, boxMoveSpliceIdx_one] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
    · have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveSpliceIdx_zero, boxMoveSpliceIdx_tail] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hb := sigma_fst_val_eq h; simp at hb
  · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at j₁
    simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₂
    have hj₁ : j₁.1 < b := j₁.isLt
    rw [boxMoveSpliceIdx_one, boxMoveSpliceIdx_zero] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
    · have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveSpliceIdx_one, boxMoveSpliceIdx_one] at h
    have hs := sigma_snd_val_eq h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
  · rw [boxMoveSpliceIdx_one, boxMoveSpliceIdx_tail] at h
    have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveSpliceIdx_tail, boxMoveSpliceIdx_zero] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveSpliceIdx_tail, boxMoveSpliceIdx_one] at h
    have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveSpliceIdx_tail, boxMoveSpliceIdx_tail] at h
    obtain ⟨rfl, hj⟩ := sigma_eq_of_add_eq (c := 2) _ _ _ _ rfl rfl h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

private def boxMoveFlipIdx {a b : ℕ} (hba : b < a) (L : List ℕ) :
    (Σ i : Fin ((a + 1) :: b :: L).length, Fin (((a + 1) :: b :: L)[i])) →
      (Σ i : Fin (a :: (b + 1) :: L).length, Fin ((a :: (b + 1) :: L)[i]))
  | ⟨⟨0, _⟩, j⟩ =>
    if hj : j.1 ≤ b then
      ⟨⟨1, by simp⟩, ⟨j.1, by
        simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
        omega⟩⟩
    else
      ⟨⟨0, by simp⟩, ⟨j.1 - 1, by
        have hjlt : j.1 < a + 1 := by simpa using j.isLt
        simp only [Fin.getElem_fin, List.getElem_cons_zero]
        omega⟩⟩
  | ⟨⟨1, _⟩, j⟩ =>
    ⟨⟨0, by simp⟩, ⟨j.1, lt_trans (by simpa using j.isLt) hba⟩⟩
  | ⟨⟨k + 2, hk⟩, j⟩ =>
    ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; exact hk⟩, j⟩

private theorem boxMoveFlipIdx_zero {a b : ℕ} (hba : b < a) (L : List ℕ)
    (hi : 0 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨0, hi⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveFlipIdx hba L ⟨⟨0, hi⟩, j⟩ =
      if hj : j.1 ≤ b then
        ⟨⟨1, by simp⟩, ⟨j.1, by
          simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]
          omega⟩⟩
      else
        ⟨⟨0, by simp⟩, ⟨j.1 - 1, by
          have hjlt : j.1 < a + 1 := by simpa using j.isLt
          simp only [Fin.getElem_fin, List.getElem_cons_zero]
          omega⟩⟩ :=
  rfl

private theorem boxMoveFlipIdx_one {a b : ℕ} (hba : b < a) (L : List ℕ)
    (hi : 1 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨1, hi⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveFlipIdx hba L ⟨⟨1, hi⟩, j⟩ =
      ⟨⟨0, by simp⟩, ⟨j.1, lt_trans (by simpa using j.isLt) hba⟩⟩ :=
  rfl

private theorem boxMoveFlipIdx_tail {a b : ℕ} (hba : b < a) (L : List ℕ) (k : ℕ)
    (hk : k + 2 < ((a + 1) :: b :: L).length)
    (j : Fin (((a + 1) :: b :: L)[(⟨k + 2, hk⟩ : Fin ((a + 1) :: b :: L).length)])) :
    boxMoveFlipIdx hba L ⟨⟨k + 2, hk⟩, j⟩ =
      ⟨⟨k + 2, by simp only [List.length_cons] at hk ⊢; exact hk⟩, j⟩ :=
  rfl

private theorem boxMoveFlipIdx_injective {a b : ℕ} (hba : b < a) (L : List ℕ) :
    Function.Injective (boxMoveFlipIdx hba L) := by
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
  rcases i₁ with _ | _ | k₁ <;> rcases i₂ with _ | _ | k₂
  · simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₁ j₂
    rw [boxMoveFlipIdx_zero, boxMoveFlipIdx_zero] at h
    split_ifs at h
    · have hs := sigma_snd_val_eq h; dsimp only at hs
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs
      have hj : j₁.1 = j₂.1 := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  · simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₁
    simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at j₂
    have hj₂ : j₂.1 < b := j₂.isLt
    rw [boxMoveFlipIdx_zero, boxMoveFlipIdx_one] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
  · rw [boxMoveFlipIdx_zero, boxMoveFlipIdx_tail] at h
    split_ifs at h <;>
      · have hb := sigma_fst_val_eq h; simp at hb
  · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at j₁
    simp only [Fin.getElem_fin, List.getElem_cons_zero] at j₂
    have hj₁ : j₁.1 < b := j₁.isLt
    rw [boxMoveFlipIdx_one, boxMoveFlipIdx_zero] at h
    split_ifs at h
    · have hb := sigma_fst_val_eq h; simp at hb
    · have hs := sigma_snd_val_eq h; dsimp only at hs; omega
  · rw [boxMoveFlipIdx_one, boxMoveFlipIdx_one] at h
    have hs := sigma_snd_val_eq h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
  · rw [boxMoveFlipIdx_one, boxMoveFlipIdx_tail] at h
    have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveFlipIdx_tail, boxMoveFlipIdx_zero] at h
    split_ifs at h <;>
      · have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveFlipIdx_tail, boxMoveFlipIdx_one] at h
    have hb := sigma_fst_val_eq h; simp at hb
  · rw [boxMoveFlipIdx_tail, boxMoveFlipIdx_tail] at h
    obtain ⟨rfl, hj⟩ := sigma_eq_of_add_eq (c := 2) _ _ _ _ rfl rfl h
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))

private theorem exists_copy_clawOfList_boxMove {V : Type*} {T : Digraph V} (hT : T.IsTournament)
    {a b : ℕ} (hba : b < a) (L : List ℕ)
    (f : (clawOfList (a :: (b + 1) :: L)).Copy T) :
    ∃ g : (clawOfList ((a + 1) :: b :: L)).Copy T, g none = f none := by
  classical
  let u : Fin a → V := fun i ↦ f (some ⟨⟨0, by simp⟩, i⟩)
  let vLast : V := f (some ⟨⟨1, by simp⟩, ⟨b, Nat.lt_succ_self b⟩⟩)
  have hu_ne : ∀ i : Fin a, u i ≠ vLast := fun i heq ↦ by
    have hinj := Option.some.inj (f.injective heq)
    have hfst := sigma_fst_val_eq hinj
    simp at hfst
  by_cases hex : ∃ i : Fin a, T.Adj (u i) vLast
  · let S : Finset (Fin a) := Finset.univ.filter fun i ↦ T.Adj (u i) vLast
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin a := S.max' hSne
    have hi₀_adj : T.Adj (u i₀) vLast := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hi₀_succ : ∀ hsucc : i₀.1 + 1 < a, T.Adj vLast (u ⟨i₀.1 + 1, hsucc⟩) := by
      intro hsucc
      let i₁ : Fin a := ⟨i₀.1 + 1, hsucc⟩
      have hnot : ¬ T.Adj (u i₁) vLast := by
        intro hadj
        have hmem : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hadj⟩
        have hle : i₁ ≤ i₀ := S.le_max' i₁ hmem
        exact Nat.not_succ_le_self i₀.1 hle
      exact (hT.adj_iff_not_adj (hu_ne i₁).symm).mpr hnot
    let branch : (i : Fin ((a + 1) :: b :: L).length) →
        Fin (((a + 1) :: b :: L)[i]) → V :=
      fun i j ↦ f (some (boxMoveSpliceIdx b L i₀ ⟨i, j⟩))
    refine ⟨clawOfListCopyOfBranches (f none) branch ?_ ?_ ?_ ?_, rfl⟩
    · intro i j
      exact (clawOfList_copy_root_ne_some f (boxMoveSpliceIdx b L i₀ ⟨i, j⟩)).symm
    · exact injective_sigma_eta (boxMoveSpliceIdx_injective b L i₀) f.injective
    · intro i h0
      rcases i with ⟨_ | _ | k, hi⟩
      · dsimp only [branch]
        rw [boxMoveSpliceIdx_zero]
        dsimp only
        split_ifs <;> try omega
        exact clawOfList_copy_adj_root f ⟨0, by simp⟩
          (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
      · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        dsimp only [branch]
        rw [boxMoveSpliceIdx_one]
        exact clawOfList_copy_adj_root f ⟨1, by simp⟩
          (by simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]; omega)
      · dsimp only [branch]
        rw [boxMoveSpliceIdx_tail]
        exact clawOfList_copy_adj_root f ⟨k + 2, by simp only [List.length_cons] at hi ⊢; exact hi⟩
          h0
    · intro i j hj1
      rcases i with ⟨_ | _ | k, hi⟩
      · simp only [Fin.getElem_fin, List.getElem_cons_zero] at hj1
        dsimp only [branch]
        rw [boxMoveSpliceIdx_zero, boxMoveSpliceIdx_zero]
        dsimp only
        by_cases hj_le : j + 1 ≤ i₀.1
        · split_ifs <;> try omega
          exact clawOfList_copy_adj_step f ⟨0, by simp⟩ j
            (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
        · by_cases hj_eq : j = i₀.1
          · split_ifs <;> try omega
            dsimp only [u, vLast] at hi₀_adj
            rw [show (⟨j, by omega⟩ : Fin a) = i₀ from Fin.ext hj_eq]
            exact hi₀_adj
          · by_cases hj_succ : j = i₀.1 + 1
            · split_ifs <;> try omega
              have hsucc : i₀.1 + 1 < a := by omega
              have hadj := hi₀_succ hsucc
              dsimp only [u, vLast] at hadj
              rw [show (⟨j + 1 - 1, by omega⟩ : Fin a) = ⟨i₀.1 + 1, hsucc⟩ from
                Fin.ext (by dsimp only; omega)]
              exact hadj
            · split_ifs <;> try omega
              have hadj := clawOfList_copy_adj_step f ⟨0, by simp⟩ (j - 1)
                (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
              rw [show (⟨j + 1 - 1, by omega⟩ : Fin a) = ⟨j - 1 + 1, by omega⟩ from
                Fin.ext (by dsimp only; omega)]
              exact hadj
      · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at hj1
        dsimp only [branch]
        rw [boxMoveSpliceIdx_one, boxMoveSpliceIdx_one]
        exact clawOfList_copy_adj_step f ⟨1, by simp⟩ j
          (by simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]; omega)
      · dsimp only [branch]
        rw [boxMoveSpliceIdx_tail, boxMoveSpliceIdx_tail]
        exact clawOfList_copy_adj_step f ⟨k + 2, by simp only [List.length_cons] at hi ⊢; exact hi⟩
          j hj1
  · have hall : ∀ i : Fin a, T.Adj vLast (u i) := fun i ↦
      (hT.adj_iff_not_adj (hu_ne i).symm).mpr fun hadj ↦ hex ⟨i, hadj⟩
    let branch : (i : Fin ((a + 1) :: b :: L).length) →
        Fin (((a + 1) :: b :: L)[i]) → V :=
      fun i j ↦ f (some (boxMoveFlipIdx hba L ⟨i, j⟩))
    refine ⟨clawOfListCopyOfBranches (f none) branch ?_ ?_ ?_ ?_, rfl⟩
    · intro i j
      exact (clawOfList_copy_root_ne_some f (boxMoveFlipIdx hba L ⟨i, j⟩)).symm
    · exact injective_sigma_eta (boxMoveFlipIdx_injective hba L) f.injective
    · intro i h0
      rcases i with ⟨_ | _ | k, hi⟩
      · dsimp only [branch]
        rw [boxMoveFlipIdx_zero]
        dsimp only
        split_ifs <;> try omega
        exact clawOfList_copy_adj_root f ⟨1, by simp⟩
          (by simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]; omega)
      · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at h0
        dsimp only [branch]
        rw [boxMoveFlipIdx_one]
        exact clawOfList_copy_adj_root f ⟨0, by simp⟩
          (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
      · dsimp only [branch]
        rw [boxMoveFlipIdx_tail]
        exact clawOfList_copy_adj_root f ⟨k + 2, by simp only [List.length_cons] at hi ⊢; exact hi⟩
          h0
    · intro i j hj1
      rcases i with ⟨_ | _ | k, hi⟩
      · simp only [Fin.getElem_fin, List.getElem_cons_zero] at hj1
        dsimp only [branch]
        rw [boxMoveFlipIdx_zero, boxMoveFlipIdx_zero]
        dsimp only
        by_cases hj_le : j + 1 ≤ b
        · split_ifs <;> try omega
          exact clawOfList_copy_adj_step f ⟨1, by simp⟩ j
            (by simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero]; omega)
        · by_cases hj_eq : j = b
          · split_ifs <;> try omega
            have hadj := hall ⟨b, hba⟩
            dsimp only [u, vLast] at hadj
            rw [show (⟨j, by omega⟩ : Fin (b + 1)) = ⟨b, Nat.lt_succ_self b⟩ from Fin.ext hj_eq]
            rw [show (⟨j + 1 - 1, by omega⟩ : Fin a) = ⟨b, hba⟩ from Fin.ext (by dsimp only; omega)]
            exact hadj
          · split_ifs <;> try omega
            have hadj := clawOfList_copy_adj_step f ⟨0, by simp⟩ (j - 1)
              (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
            rw [show (⟨j + 1 - 1, by omega⟩ : Fin a) = ⟨j - 1 + 1, by omega⟩ from
              Fin.ext (by dsimp only; omega)]
            exact hadj
      · simp only [Fin.getElem_fin, List.getElem_cons_succ, List.getElem_cons_zero] at hj1
        dsimp only [branch]
        rw [boxMoveFlipIdx_one, boxMoveFlipIdx_one]
        exact clawOfList_copy_adj_step f ⟨0, by simp⟩ j
          (by simp only [Fin.getElem_fin, List.getElem_cons_zero]; omega)
      · dsimp only [branch]
        rw [boxMoveFlipIdx_tail, boxMoveFlipIdx_tail]
        exact clawOfList_copy_adj_step f ⟨k + 2, by simp only [List.length_cons] at hi ⊢; exact hi⟩
          j hj1

/-- **Saks–Sós single box-move step**: if `xi` is obtained from `mu` by moving one box from a
smaller part to a larger part (`mu.IsBoxMove xi`) and `T` is a tournament, then any copy of
`clawDigraph mu` in `T` yields a copy of `clawDigraph xi` in `T` with the same root. -/
theorem exists_copy_clawDigraph_of_isBoxMove {m : ℕ} {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) {mu xi : Nat.Partition m} (hmove : mu.IsBoxMove xi)
    (f : (clawDigraph mu).Copy T) :
    ∃ g : (clawDigraph xi).Copy T, g none = f none := by
  obtain ⟨a, b, hba, hparts⟩ := Nat.Partition.isBoxMove_iff.mp hmove
  let S : Multiset ℕ := ({a + 1, b} : Multiset ℕ).filter (· ≠ 0)
  have hsub : ({a, b + 1} : Multiset ℕ) ≤ mu.parts := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ ({a, b + 1} : Multiset ℕ)
    · have hnotS : x ∉ S := by
        simp only [S, Multiset.mem_filter, Multiset.insert_eq_cons, Multiset.mem_cons,
          Multiset.mem_singleton]
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        omega
      have hcnt := congrArg (Multiset.count x) hparts
      rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr hnotS, add_zero]
        at hcnt
      omega
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  let R : Multiset ℕ := mu.parts - {a, b + 1}
  have hmu_eq : mu.parts = R + {a, b + 1} := (tsub_add_cancel_of_le hsub).symm
  have hxi_eq : xi.parts = R + S := by
    have h' : xi.parts + {a, b + 1} = (R + S) + {a, b + 1} := by
      calc xi.parts + {a, b + 1}
        _ = mu.parts + S := hparts
        _ = R + {a, b + 1} + S := by rw [hmu_eq]
        _ = (R + S) + {a, b + 1} := by ac_rfl
    exact add_right_cancel h'
  let L_R : List ℕ := R.sort (· ≥ ·)
  have hLR : (L_R : Multiset ℕ) = R := Multiset.sort_eq R (· ≥ ·)
  have hmu_parts : mu.parts = ((a :: (b + 1) :: L_R : List ℕ) : Multiset ℕ) := by
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, hLR, hmu_eq, Multiset.insert_eq_cons, add_comm,
      Multiset.cons_add, Multiset.singleton_add]
  have hperm_mu : (a :: (b + 1) :: L_R).Perm (mu.parts.sort (· ≥ ·)) :=
    Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hmu_parts])
  let f_sort : (clawOfList (mu.parts.sort (· ≥ ·))).Copy T :=
    f.comp (Digraph.Copy.ofLE (le_of_eq (clawDigraph_def mu).symm))
  let f₀ : (clawOfList (a :: (b + 1) :: L_R)).Copy T :=
    f_sort.comp (Digraph.Copy.ofIso (isoClawOfListOfPerm hperm_mu))
  have hf₀_none : f₀ none = f none := by
    change f_sort ((isoClawOfListOfPerm hperm_mu) none) = f none
    rw [isoClawOfListOfPerm_none]
    rfl
  obtain ⟨g_raw, hg_raw⟩ := exists_copy_clawOfList_boxMove hT hba L_R f₀
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · have hS0 : S = {a + 1} := by
      apply Multiset.ext.mpr
      intro z
      simp only [S, Multiset.insert_eq_cons, Multiset.count_filter, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have hxi_parts : xi.parts = (((a + 1) :: L_R : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.cons_coe, hLR, hxi_eq, hS0, add_comm, Multiset.singleton_add]
    let g_drop : (clawOfList ((a + 1) :: L_R)).Copy T :=
      g_raw.comp (dropSecondZeroCopy (a + 1) L_R)
    refine ⟨clawDigraphCopyOfPerm hxi_parts g_drop, ?_⟩
    rw [clawDigraphCopyOfPerm_none]
    exact (congrArg g_raw (dropSecondZeroCopy_none (a + 1) L_R)).trans (hg_raw.trans hf₀_none)
  · have hSpos : S = {a + 1, b} := by
      apply Multiset.ext.mpr
      intro z
      simp only [S, Multiset.insert_eq_cons, Multiset.count_filter, Multiset.count_cons,
        Multiset.count_singleton]
      split_ifs <;> omega
    have hxi_parts : xi.parts = (((a + 1) :: b :: L_R : List ℕ) : Multiset ℕ) := by
      rw [← Multiset.cons_coe, ← Multiset.cons_coe, hLR, hxi_eq, hSpos, Multiset.insert_eq_cons,
        add_comm, Multiset.cons_add, Multiset.singleton_add]
    refine ⟨clawDigraphCopyOfPerm hxi_parts g_raw, ?_⟩
    rw [clawDigraphCopyOfPerm_none]
    exact hg_raw.trans hf₀_none

/-- **Saks–Sós root-preserving dominance lemma**: if `lam` dominates `mu` and `T` is a
tournament, then any copy of `clawDigraph mu` in `T` yields a copy of `clawDigraph lam` in `T`
with the same root vertex `none`. -/
theorem exists_copy_clawDigraph_root_eq_of_dominates {m : ℕ} {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) {lam mu : Nat.Partition m} (hdom : lam.Dominates mu)
    (f : (clawDigraph mu).Copy T) :
    ∃ g : (clawDigraph lam).Copy T, g none = f none := by
  have hrt := Nat.Partition.dominates_iff_reflTransGen_isBoxMove.mp hdom
  clear hdom
  induction hrt with
  | refl => exact ⟨f, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := exists_copy_clawDigraph_of_isBoxMove hT hbc g
    exact ⟨g', hg'.trans hg⟩

/-- **Saks–Sós dominance lemma**: if `lam` dominates `mu` and a tournament `T` contains a copy of
`clawDigraph mu`, then `T` also contains a copy of `clawDigraph lam`. -/
theorem containsCopy_clawDigraph_of_dominates {m : ℕ} {V : Type*} {T : Digraph V}
    (hT : T.IsTournament) {lam mu : Nat.Partition m} (hdom : lam.Dominates mu)
    (hmu : (clawDigraph mu).ContainsCopy T) :
    (clawDigraph lam).ContainsCopy T := by
  obtain ⟨f⟩ := hmu
  obtain ⟨g, hg_none⟩ := exists_copy_clawDigraph_root_eq_of_dominates hT hdom f
  exact ⟨g⟩

end Papers.arxiv_2608_06073
