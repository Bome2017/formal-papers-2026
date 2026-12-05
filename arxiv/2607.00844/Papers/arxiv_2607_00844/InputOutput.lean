module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "Experiment Design for Set-membership Identification: From Prior Knowledge to
   Universal Inputs", arXiv:2607.00844 (v1), https://arxiv.org/abs/2607.00844. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00844.Defs

/-!
# Input-Output ARX Systems and State-Space Lifting (`arXiv:2607.00844v1`, Section 5)

Formalizes Section 5 (`i-o.tex`):
- ARX definitions (`ARXState`, `arxLagP`, `arxLagQ`, `arxStepOutput`, `IsARXTrajectory`) and
  state-space lifting (`arxState`, `arxNoiseLift`, `arxA`, `arxB`, `arxToSS`, `arxToSS_injective`).
- Noise norm preservation (`euclidNorm_arxNoiseLift`), exact trajectory equivalence
  (`isARXTrajectory_iff_isTrajectory`, `exists_arxTrajectory_of_isTrajectory_arxNoiseLift`), and
  universal input transfer (`arxUniversal_of_isUniversalInput`).
- Non-openness (`interior_arxToSS_image_eq_empty`, `not_isOpen_arxToSS_image`,
  `exists_pairSpectralNorm_lt_not_mem_arxToSS`).

Source discrepancies: none (the codomain dimension typo `ℝ^{m × m(M+1)}` in `i-o.tex:20,22,53`
is read
with output dimension `p` matching `y(t) ∈ ℝ^p` in `i-o.tex:9,48` and `examples.tex:51,58`).
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2607_00844

section ARXDefinitions

/-- State index type `(Fin M × m) ⊕ (Fin L × p)` of dimension `mM + pL` (`i-o.tex:29-34`). -/
abbrev ARXState (m p : Type*) (M L : ℕ) : Type _ :=
  (Fin M × m) ⊕ (Fin L × p)

/-- Lag-`i` output matrix `P_{i+1} ∈ ℝ^{p × p}` extracted from `P = [P_L, …, P_1]`. -/
def arxLagP {p : Type*} {L : ℕ} (P : Matrix p (Fin L × p) ℝ) (i : Fin L) : Matrix p p ℝ :=
  Matrix.of fun r b ↦ P r (⟨L - 1 - (i : ℕ), by omega⟩, b)

theorem arxLagP_def {p : Type*} {L : ℕ} (P : Matrix p (Fin L × p) ℝ) (i : Fin L) :
    arxLagP P i = Matrix.of fun r b ↦ P r (⟨L - 1 - (i : ℕ), by omega⟩, b) := by rfl

@[simp] theorem arxLagP_apply {p : Type*} {L : ℕ} (P : Matrix p (Fin L × p) ℝ)
    (i : Fin L) (r b : p) : arxLagP P i r b = P r (⟨L - 1 - (i : ℕ), by omega⟩, b) := by rfl

/-- Lag-`j` input matrix `Q_j ∈ ℝ^{p × m}` extracted from `Q = [Q_M, …, Q_0]`. -/
def arxLagQ {p m : Type*} {M : ℕ} (Q : Matrix p (Fin (M + 1) × m) ℝ) (j : Fin (M + 1)) :
    Matrix p m ℝ :=
  Matrix.of fun r a ↦ Q r (⟨M - (j : ℕ), by omega⟩, a)

theorem arxLagQ_def {p m : Type*} {M : ℕ} (Q : Matrix p (Fin (M + 1) × m) ℝ) (j : Fin (M + 1)) :
    arxLagQ Q j = Matrix.of fun r a ↦ Q r (⟨M - (j : ℕ), by omega⟩, a) := by rfl

@[simp] theorem arxLagQ_apply {p m : Type*} {M : ℕ} (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (j : Fin (M + 1)) (r : p) (a : m) :
    arxLagQ Q j r a = Q r (⟨M - (j : ℕ), by omega⟩, a) := by rfl

/-- Deterministic ARX one-step prediction
`∑_{i=1}^L P_i y(t - i) + ∑_{j=0}^M Q_j u(t - j)` at `t : ℕ` (`i-o.tex:9`). -/
def arxStepOutput {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) : p → ℝ :=
  fun r ↦ (∑ k : Fin L, ∑ b : p, P r (k, b) * y ((t : ℤ) - (L : ℤ) + (k : ℤ)) b) +
    (∑ k : Fin (M + 1), ∑ a : m, Q r (k, a) * u ((t : ℤ) - (M : ℤ) + (k : ℤ)) a)

theorem arxStepOutput_def {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) :
    arxStepOutput P Q u y t = fun r ↦
      (∑ k : Fin L, ∑ b : p, P r (k, b) * y ((t : ℤ) - (L : ℤ) + (k : ℤ)) b) +
        (∑ k : Fin (M + 1), ∑ a : m, Q r (k, a) * u ((t : ℤ) - (M : ℤ) + (k : ℤ)) a) := by rfl

/-- Lag-indexed form `∑_{i=1}^L P_i y(t - i) + ∑_{j=0}^M Q_j u(t - j)` (`i-o.tex:9`). -/
theorem arxStepOutput_eq_sum_lags {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) :
    arxStepOutput P Q u y t = (∑ i : Fin L, arxLagP P i *ᵥ y ((t : ℤ) - ((i : ℤ) + 1))) +
      ∑ j : Fin (M + 1), arxLagQ Q j *ᵥ u ((t : ℤ) - (j : ℤ)) := by
  ext r; rw [arxStepOutput_def, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]; dsimp only
  congr 1
  · let eL : Fin L ≃ Fin L :=
      { toFun := fun i ↦ ⟨L - 1 - (i : ℕ), by omega⟩
        invFun := fun k ↦ ⟨L - 1 - (k : ℕ), by omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [← eL.sum_comp (fun k : Fin L ↦ ∑ b : p, P r (k, b) * y ((t : ℤ) - (L : ℤ) + (k : ℤ)) b)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : (t : ℤ) - (L : ℤ) + ((L - 1 - (i : ℕ) : ℕ) : ℤ) = (t : ℤ) - ((i : ℤ) + 1) := by
      have h1 : (i : ℕ) + 1 ≤ L := i.isLt; omega
    simp [Matrix.mulVec, dotProduct, arxLagP_apply, hz, eL]
  · let eM : Fin (M + 1) ≃ Fin (M + 1) :=
      { toFun := fun j ↦ ⟨M - (j : ℕ), by omega⟩
        invFun := fun k ↦ ⟨M - (k : ℕ), by omega⟩
        left_inv := fun j ↦ Fin.ext (by dsimp; omega)
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [← eM.sum_comp
      (fun k : Fin (M + 1) ↦ ∑ a : m, Q r (k, a) * u ((t : ℤ) - (M : ℤ) + (k : ℤ)) a)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hz : (t : ℤ) - (M : ℤ) + ((M - (j : ℕ) : ℕ) : ℤ) = (t : ℤ) - (j : ℤ) := by
      have h1 : (j : ℕ) ≤ M := Nat.le_of_lt_succ j.isLt; omega
    simp [Matrix.mulVec, dotProduct, arxLagQ_apply, hz, eM]

/-- Input-output trajectory predicate for ARX system `(P, Q)` under noise bound `ε`. -/
def IsARXTrajectory {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (ε : ℝ) (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) : Prop :=
  ∃ v : ℕ → p → ℝ, (∀ t : ℕ, euclidNorm (v t) ≤ ε) ∧
    (∀ t : ℕ, y t = arxStepOutput P Q u y t + v t)

theorem isARXTrajectory_def {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (ε : ℝ) (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) :
    IsARXTrajectory P Q ε u y = (∃ v : ℕ → p → ℝ, (∀ t : ℕ, euclidNorm (v t) ≤ ε) ∧
      (∀ t : ℕ, y t = arxStepOutput P Q u y t + v t)) := by rfl

@[simp] theorem isARXTrajectory_zero_iff {p m : Type*} [Fintype p] [Fintype m] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) :
    IsARXTrajectory P Q 0 u y ↔ ∀ t : ℕ, y t = arxStepOutput P Q u y t := by
  rw [isARXTrajectory_def]
  refine ⟨fun ⟨v, hv, hy⟩ t ↦ ?_, fun hy ↦ ⟨0, fun _ ↦ by simp, fun t ↦ by simp [hy t]⟩⟩
  have hv0 : v t = 0 := (euclidNorm_eq_zero_iff _).mp (le_antisymm (hv t) (euclidNorm_nonneg _))
  simp [hy t, hv0]

/-- Lifted state vector `x(t) = [u_{[t-M, t-1]}; y_{[t-L, t-1]}]` (`i-o.tex:30-35`). -/
def arxState {m p : Type*} {M L : ℕ} (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) :
    ARXState m p M L → ℝ
  | Sum.inl (k, a) => u ((t : ℤ) - (M : ℤ) + (k : ℤ)) a
  | Sum.inr (l, b) => y ((t : ℤ) - (L : ℤ) + (l : ℤ)) b

@[simp] theorem arxState_inl {m p : Type*} {M L : ℕ} (u : ℤ → m → ℝ) (y : ℤ → p → ℝ)
    (t : ℕ) (k : Fin M) (a : m) :
    arxState (m := m) (p := p) (M := M) (L := L) u y t (Sum.inl (k, a)) =
      u ((t : ℤ) - (M : ℤ) + (k : ℤ)) a := by rfl

@[simp] theorem arxState_inr {m p : Type*} {M L : ℕ} (u : ℤ → m → ℝ) (y : ℤ → p → ℝ)
    (t : ℕ) (l : Fin L) (b : p) :
    arxState (m := m) (p := p) (M := M) (L := L) u y t (Sum.inr (l, b)) =
      y ((t : ℤ) - (L : ℤ) + (l : ℤ)) b := by rfl

/-- Lifted process noise `w(t) = [0; I_p] v(t)` (`i-o.tex:35-38`). -/
def arxNoiseLift {m p : Type*} {M L : ℕ} (v : p → ℝ) : ARXState m p M L → ℝ
  | Sum.inl _ => 0
  | Sum.inr (l, b) => if (l : ℕ) + 1 = L then v b else 0

@[simp] theorem arxNoiseLift_inl {m p : Type*} {M L : ℕ} (v : p → ℝ) (c : Fin M × m) :
    arxNoiseLift (m := m) (p := p) (M := M) (L := L) v (Sum.inl c) = 0 := by rfl

@[simp] theorem arxNoiseLift_inr {m p : Type*} {M L : ℕ} (v : p → ℝ) (l : Fin L) (b : p) :
    arxNoiseLift (m := m) (p := p) (M := M) (L := L) v (Sum.inr (l, b)) =
      if (l : ℕ) + 1 = L then v b else 0 := by rfl

/-- Noise norm preservation `euclidNorm (w t) = euclidNorm (v t)` (`i-o.tex:14, 38, 77`). -/
theorem euclidNorm_arxNoiseLift {m p : Type*} [Fintype m] [Fintype p] {M L : ℕ}
    (hL : 0 < L) (v : p → ℝ) :
    euclidNorm (arxNoiseLift (m := m) (p := p) (M := M) (L := L) v) = euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def]; congr 1
  rw [dotProduct, dotProduct, Fintype.sum_sum_type]
  have hleft : (∑ c : Fin M × m, arxNoiseLift (m := m) (p := p) (M := M) (L := L) v (Sum.inl c) *
      arxNoiseLift (m := m) (p := p) (M := M) (L := L) v (Sum.inl c)) = 0 := by simp
  rw [hleft, zero_add, Fintype.sum_prod_type]
  let l₀ : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
  rw [Finset.sum_eq_single l₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp [show (l₀ : ℕ) + 1 = L by dsimp [l₀]; omega]
  · intro l _ hne; simp [show (l : ℕ) + 1 ≠ L from fun heq ↦ hne (Fin.ext (by dsimp [l₀]; omega))]

/-- Lifted state-transition matrix `A` from `(P, Q)` (`i-o.tex:43-65`). -/
def arxA {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ) :
    Matrix (ARXState m p M L) (ARXState m p M L) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl (k, a), Sum.inl (k', a') => if (k' : ℕ) = (k : ℕ) + 1 ∧ a' = a then 1 else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (l, b), Sum.inl (k', a') => if (l : ℕ) + 1 < L then 0 else Q b (k'.castSucc, a')
    | Sum.inr (l, b), Sum.inr (l', b') =>
        if (l : ℕ) + 1 < L then (if (l' : ℕ) = (l : ℕ) + 1 ∧ b' = b then 1 else 0) else P b (l', b')

@[simp] theorem arxA_inl_inl {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ) (k k' : Fin M) (a a' : m) :
    arxA P Q (Sum.inl (k, a)) (Sum.inl (k', a')) =
      if (k' : ℕ) = (k : ℕ) + 1 ∧ a' = a then 1 else 0 := by rfl

@[simp] theorem arxA_inl_inr {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (c₁ : Fin M × m) (c₂ : Fin L × p) : arxA P Q (Sum.inl c₁) (Sum.inr c₂) = 0 := by rfl

@[simp] theorem arxA_inr_inl {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (l : Fin L) (b : p) (k' : Fin M) (a' : m) :
    arxA P Q (Sum.inr (l, b)) (Sum.inl (k', a')) =
      if (l : ℕ) + 1 < L then 0 else Q b (k'.castSucc, a') := by rfl

@[simp] theorem arxA_inr_inr {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ) (l l' : Fin L) (b b' : p) :
    arxA P Q (Sum.inr (l, b)) (Sum.inr (l', b')) = if (l : ℕ) + 1 < L then
      (if (l' : ℕ) = (l : ℕ) + 1 ∧ b' = b then 1 else 0) else P b (l', b') := by rfl

/-- Lifted input matrix `B = [B_1; Q_0]` (`i-o.tex:46-65`). -/
def arxB {m p : Type*} [DecidableEq m] {M L : ℕ} (Q : Matrix p (Fin (M + 1) × m) ℝ) :
    Matrix (ARXState m p M L) m ℝ :=
  Matrix.of fun r a' ↦ match r with
    | Sum.inl (k, a) => if (k : ℕ) + 1 = M ∧ a' = a then 1 else 0
    | Sum.inr (l, b) => if (l : ℕ) + 1 < L then 0 else Q b (Fin.last M, a')

@[simp] theorem arxB_inl {m p : Type*} [DecidableEq m] {M L : ℕ}
    (Q : Matrix p (Fin (M + 1) × m) ℝ) (k : Fin M) (a a' : m) :
    arxB (L := L) Q (Sum.inl (k, a)) a' = if (k : ℕ) + 1 = M ∧ a' = a then 1 else 0 := by rfl

@[simp] theorem arxB_inr {m p : Type*} [DecidableEq m] {M L : ℕ}
    (Q : Matrix p (Fin (M + 1) × m) ℝ) (l : Fin L) (b : p) (a' : m) :
    arxB (M := M) Q (Sum.inr (l, b)) a' =
      if (l : ℕ) + 1 < L then 0 else Q b (Fin.last M, a') := by rfl

/-- State-space lift `(P, Q) ↦ (A, B)` (`i-o.tex:43-76`). -/
def arxToSS {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ) :
    Matrix (ARXState m p M L) (ARXState m p M L) ℝ × Matrix (ARXState m p M L) m ℝ :=
  (arxA pq.1 pq.2, arxB pq.2)

theorem arxToSS_def {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ) :
    arxToSS pq = (arxA pq.1 pq.2, arxB pq.2) := by rfl

@[simp] theorem arxToSS_fst {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ) :
    (arxToSS pq).1 = arxA pq.1 pq.2 := by rfl

@[simp] theorem arxToSS_snd {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ) :
    (arxToSS pq).2 = arxB pq.2 := by rfl

/-- When `0 < L`, `arxToSS` is injective. -/
theorem arxToSS_injective {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ} (hL : 0 < L) :
    Function.Injective (arxToSS (m := m) (p := p) (M := M) (L := L)) := by
  rintro ⟨P₁, Q₁⟩ ⟨P₂, Q₂⟩ h
  have hA := congrArg Prod.fst h; have hB := congrArg Prod.snd h
  rw [arxToSS_fst, arxToSS_fst] at hA; rw [arxToSS_snd, arxToSS_snd] at hB
  let l₀ : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
  have hl₀ : ¬ ((l₀ : ℕ) + 1 < L) := by dsimp [l₀]; omega
  ext r c
  · rcases c with ⟨l', b'⟩
    simpa [hl₀] using congrArg (fun M ↦ M (Sum.inr (l₀, r)) (Sum.inr (l', b'))) hA
  · rcases c with ⟨k, a⟩; refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simpa [hl₀] using congrArg (fun M ↦ M (Sum.inr (l₀, r)) a) hB
    · simpa [hl₀] using congrArg (fun M ↦ M (Sum.inr (l₀, r)) (Sum.inl (k', a))) hA

end ARXDefinitions

section TrajectoryEquivalence

private lemma arx_mulVec_add_mulVec_inl {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) (k : Fin M) (a : m) :
    (arxA P Q *ᵥ arxState (M := M) (L := L) u y t +
      arxB (L := L) Q *ᵥ (fun a' ↦ u t a')) (Sum.inl (k, a)) =
      arxState (M := M) (L := L) u y (t + 1) (Sum.inl (k, a)) := by
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hright : (∑ x : Fin L × p, arxA P Q (Sum.inl (k, a)) (Sum.inr x) *
      arxState (M := M) (L := L) u y t (Sum.inr x)) = 0 := by simp
  rw [hright, add_zero]
  by_cases hk : (k : ℕ) + 1 < M
  · let k₀ : Fin M := ⟨(k : ℕ) + 1, hk⟩
    have hA : (∑ k' : Fin M, ∑ a' : m, arxA P Q (Sum.inl (k, a)) (Sum.inl (k', a')) *
        arxState (M := M) (L := L) u y t (Sum.inl (k', a'))) =
        u ((t : ℤ) - (M : ℤ) + (k₀ : ℤ)) a := by
      rw [Finset.sum_eq_single k₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ _) h)]
        · simp [k₀]
        · intro a' _ hne; simp [hne]
      · intro k' _ hne; exact Finset.sum_eq_zero fun a' _ ↦ by
          simp [show ¬ ((k' : ℕ) = (k : ℕ) + 1 ∧ a' = a) from
            fun h ↦ hne (Fin.ext (by dsimp [k₀]; exact h.1))]
    have hB : (∑ a' : m, arxB (L := L) Q (Sum.inl (k, a)) a' * u t a') = 0 :=
      Finset.sum_eq_zero fun a' _ ↦ by simp [show (k : ℕ) + 1 ≠ M by omega]
    have hk₀ : ((k₀ : Fin M) : ℤ) = (k : ℤ) + 1 := by
      change (((k : ℕ) + 1 : ℕ) : ℤ) = (k : ℤ) + 1; omega
    rw [hA, hB, add_zero, arxState_inl, show ((t + 1 : ℕ) : ℤ) - (M : ℤ) + (k : ℤ) =
      (t : ℤ) - (M : ℤ) + (k₀ : ℤ) by rw [hk₀, Nat.cast_add, Nat.cast_one]; ring]
  · have hk_eq : (k : ℕ) + 1 = M := by omega
    have hA : (∑ k' : Fin M, ∑ a' : m, arxA P Q (Sum.inl (k, a)) (Sum.inl (k', a')) *
        arxState (M := M) (L := L) u y t (Sum.inl (k', a'))) = 0 :=
      Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun a' _ ↦ by
        simp [show (k' : ℕ) ≠ (k : ℕ) + 1 by omega]
    have hB : (∑ a' : m, arxB (L := L) Q (Sum.inl (k, a)) a' * u t a') = u t a := by
      rw [Finset.sum_eq_single a _ (fun h ↦ absurd (Finset.mem_univ _) h)]
      · simp [hk_eq]
      · intro a' _ hne; simp [hne]
    have hkZ : (k : ℤ) = (M : ℤ) - 1 := by omega
    rw [hA, zero_add, hB, arxState_inl, show ((t + 1 : ℕ) : ℤ) - (M : ℤ) + (k : ℤ) = (t : ℤ) by
      rw [hkZ, Nat.cast_add, Nat.cast_one]; ring]

private lemma arx_mulVec_add_mulVec_inr_lt {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) {l : Fin L} (hl : (l : ℕ) + 1 < L) (b : p) :
    (arxA P Q *ᵥ arxState (M := M) (L := L) u y t +
      arxB (L := L) Q *ᵥ (fun a' ↦ u t a')) (Sum.inr (l, b)) =
      arxState (M := M) (L := L) u y (t + 1) (Sum.inr (l, b)) := by
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hleft : (∑ k' : Fin M, ∑ a' : m, arxA P Q (Sum.inr (l, b)) (Sum.inl (k', a')) *
      arxState (M := M) (L := L) u y t (Sum.inl (k', a'))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hl]
  have hB : (∑ a' : m, arxB (M := M) Q (Sum.inr (l, b)) a' * u t a') = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [hl]
  rw [hleft, zero_add, hB, add_zero, Fintype.sum_prod_type]
  let l₀ : Fin L := ⟨(l : ℕ) + 1, hl⟩
  rw [Finset.sum_eq_single l₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single b _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have hl₀ : ((l₀ : Fin L) : ℤ) = (l : ℤ) + 1 := by
        change (((l : ℕ) + 1 : ℕ) : ℤ) = (l : ℤ) + 1; omega
      have hl₀_eq : (l₀ : ℕ) = (l : ℕ) + 1 := rfl
      simp only [arxA_inr_inr, hl, ↓reduceIte, arxState_inr, hl₀_eq, true_and,
        ↓reduceIte, one_mul]
      rw [show ((t + 1 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ) = (t : ℤ) - (L : ℤ) + (l₀ : ℤ) by
        rw [hl₀, Nat.cast_add, Nat.cast_one]; ring]
    · intro b' _ hne; simp [hl, hne]
  · intro l' _ hne; exact Finset.sum_eq_zero fun b' _ ↦ by
      simp [hl, show ¬ ((l' : ℕ) = (l : ℕ) + 1 ∧ b' = b) from
        fun h ↦ hne (Fin.ext (by dsimp [l₀]; exact h.1))]

private lemma arx_mulVec_add_mulVec_inr_last {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (t : ℕ) {l : Fin L} (hl : ¬ ((l : ℕ) + 1 < L)) (b : p) :
    (arxA P Q *ᵥ arxState (M := M) (L := L) u y t +
      arxB (L := L) Q *ᵥ (fun a' ↦ u t a')) (Sum.inr (l, b)) =
      arxStepOutput P Q u y t b := by
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, arxStepOutput_def]; dsimp only
  have hL : (∑ l' : Fin L, ∑ b' : p, arxA P Q (Sum.inr (l, b)) (Sum.inr (l', b')) *
      arxState (M := M) (L := L) u y t (Sum.inr (l', b'))) =
      ∑ k : Fin L, ∑ b' : p, P b (k, b') * y ((t : ℤ) - (L : ℤ) + (k : ℤ)) b' :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hl]
  have hQbar : (∑ k' : Fin M, ∑ a' : m, arxA P Q (Sum.inr (l, b)) (Sum.inl (k', a')) *
      arxState (M := M) (L := L) u y t (Sum.inl (k', a'))) =
      ∑ k' : Fin M, ∑ a' : m, Q b (k'.castSucc, a') * u ((t : ℤ) - (M : ℤ) + (k' : ℤ)) a' :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hl]
  have hQ0 : (∑ a' : m, arxB (M := M) Q (Sum.inr (l, b)) a' * u t a') =
      ∑ a' : m, Q b (Fin.last M, a') * u t a' :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [hl]
  have hlast : (∑ a : m, Q b (Fin.last M, a) *
      u ((t : ℤ) - (M : ℤ) + ((Fin.last M : Fin (M + 1)) : ℤ)) a) =
      ∑ a : m, Q b (Fin.last M, a) * u t a :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.val_last]
  rw [hL, hQbar, hQ0, Fin.sum_univ_castSucc, hlast]; simp only [Fin.val_castSucc]; ring

/-- One-step ARX update holds iff the lifted state-space update holds with `arxNoiseLift v`. -/
theorem arxState_succ_iff {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hL : 0 < L) (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) (v : p → ℝ) (t : ℕ) :
    y t = arxStepOutput P Q u y t + v ↔
      arxState u y (t + 1) =
        arxA P Q *ᵥ arxState u y t + arxB (L := L) Q *ᵥ (fun a' ↦ u t a') +
          arxNoiseLift (m := m) (p := p) (M := M) (L := L) v := by
  let l₀ : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
  have hl₀_eq : (l₀ : ℕ) + 1 = L := by dsimp [l₀]; omega
  have hl₀_not_lt : ¬ ((l₀ : ℕ) + 1 < L) := by dsimp [l₀]; omega
  constructor
  · intro hy; ext (⟨k, a⟩ | ⟨l, b⟩)
    · rw [Pi.add_apply, arx_mulVec_add_mulVec_inl, arxNoiseLift_inl, add_zero]
    · by_cases hl : (l : ℕ) + 1 < L
      · rw [Pi.add_apply, arx_mulVec_add_mulVec_inr_lt P Q u y t hl, arxNoiseLift_inr,
          ite_eq_right (by omega), add_zero]
      · have hl_eq : (l : ℕ) + 1 = L := by omega
        have hlZ : (l : ℤ) = (L : ℤ) - 1 := by omega
        have hz : ((t + 1 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ) = (t : ℤ) := by
          rw [hlZ, Nat.cast_add, Nat.cast_one]; ring
        rw [Pi.add_apply, arx_mulVec_add_mulVec_inr_last P Q u y t hl, arxNoiseLift_inr,
          ite_eq_left hl_eq, arxState_inr, hz]
        exact congrFun hy b
  · intro hss; ext b; have hb := congrFun hss (Sum.inr (l₀, b))
    have hlZ : (l₀ : ℤ) = (L : ℤ) - 1 := by dsimp [l₀]; omega
    have hz : ((t + 1 : ℕ) : ℤ) - (L : ℤ) + (l₀ : ℤ) = (t : ℤ) := by
      rw [hlZ, Nat.cast_add, Nat.cast_one]; ring
    rwa [Pi.add_apply, arx_mulVec_add_mulVec_inr_last P Q u y t hl₀_not_lt, arxNoiseLift_inr,
      ite_eq_left hl₀_eq, arxState_inr, hz] at hb

/-- Exact trajectory equivalence between an ARX trajectory `(u, y)` and its lifted state-space
trajectory `(u |_{ℕ}, x)` (`i-o.tex:29-39`). -/
theorem isARXTrajectory_iff_isTrajectory {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hL : 0 < L) (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (ε : ℝ) (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) :
    IsARXTrajectory P Q ε u y ↔
      IsTrajectory (arxToSS (P, Q)).1 (arxToSS (P, Q)).2 ε
        (fun t : ℕ ↦ u t) (arxState u y) := by
  rw [isARXTrajectory_def, isTrajectory_def]; constructor
  · rintro ⟨v, hv, hy⟩
    exact ⟨fun t ↦ arxNoiseLift (v t), fun t ↦ by rw [euclidNorm_arxNoiseLift hL]; exact hv t,
      fun t ↦ (arxState_succ_iff hL P Q u y (v t) t).mp (hy t)⟩
  · rintro ⟨w, hw, hx⟩
    let l₀ : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
    have hl₀_not_lt : ¬ ((l₀ : ℕ) + 1 < L) := by dsimp [l₀]; omega
    refine ⟨fun t b ↦ w t (Sum.inr (l₀, b)), fun t ↦ ?_, fun t ↦ ?_⟩
    · have hnorm : euclidNorm (fun b ↦ w t (Sum.inr (l₀, b))) ≤ euclidNorm (w t) := by
        rw [euclidNorm_def, euclidNorm_def]; refine Real.sqrt_le_sqrt ?_
        rw [dotProduct, dotProduct, Fintype.sum_sum_type]
        calc ∑ b : p, w t (Sum.inr (l₀, b)) * w t (Sum.inr (l₀, b))
            ≤ ∑ l : Fin L, ∑ b : p, w t (Sum.inr (l, b)) * w t (Sum.inr (l, b)) :=
              Finset.single_le_sum
                (f := fun l : Fin L ↦ ∑ b : p, w t (Sum.inr (l, b)) * w t (Sum.inr (l, b)))
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ l₀)
          _ = ∑ a₂ : Fin L × p, w t (Sum.inr a₂) * w t (Sum.inr a₂) :=
              (Fintype.sum_prod_type (fun a₂ : Fin L × p ↦
                w t (Sum.inr a₂) * w t (Sum.inr a₂))).symm
          _ ≤ (∑ c : Fin M × m, w t (Sum.inl c) * w t (Sum.inl c)) +
                ∑ a₂ : Fin L × p, w t (Sum.inr a₂) * w t (Sum.inr a₂) :=
              le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      exact hnorm.trans (hw t)
    · ext b; have hb := congrFun (hx t) (Sum.inr (l₀, b))
      have hlZ : (l₀ : ℤ) = (L : ℤ) - 1 := by dsimp [l₀]; omega
      have hz : ((t + 1 : ℕ) : ℤ) - (L : ℤ) + (l₀ : ℤ) = (t : ℤ) := by
        rw [hlZ, Nat.cast_add, Nat.cast_one]; ring
      rwa [arxToSS_fst, arxToSS_snd, Pi.add_apply,
        arx_mulVec_add_mulVec_inr_last P Q u y t hl₀_not_lt, arxState_inr, hz] at hb

/-- Inverse reconstruction: any state-space trajectory of `arxToSS (P, Q)` driven by structured
noise `w t = arxNoiseLift (v t)` (`‖v(t)‖ ≤ ε`) arises from an ARX trajectory `(u, y)`. -/
theorem exists_arxTrajectory_of_isTrajectory_arxNoiseLift {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hL : 0 < L) (P : Matrix p (Fin L × p) ℝ) (Q : Matrix p (Fin (M + 1) × m) ℝ)
    (ε : ℝ) (uNat : ℕ → m → ℝ) (x : ℕ → ARXState m p M L → ℝ) (v : ℕ → p → ℝ)
    (hv : ∀ t : ℕ, euclidNorm (v t) ≤ ε)
    (hx : ∀ t : ℕ, x (t + 1) =
      (arxToSS (P, Q)).1 *ᵥ x t + (arxToSS (P, Q)).2 *ᵥ uNat t + arxNoiseLift (v t)) :
    ∃ (u : ℤ → m → ℝ) (y : ℤ → p → ℝ),
      (∀ t : ℕ, u t = uNat t) ∧ (∀ t : ℕ, x t = arxState u y t) ∧ IsARXTrajectory P Q ε u y := by
  let l₀ : Fin L := ⟨L - 1, Nat.sub_lt hL one_pos⟩
  let u : ℤ → m → ℝ := fun z ↦ if _ : 0 ≤ z then uNat z.toNat
    else if _ : (-M : ℤ) ≤ z then fun a ↦ x 0 (Sum.inl (⟨(z + M).toNat, by omega⟩, a)) else 0
  let y : ℤ → p → ℝ := fun z ↦ if _ : 0 ≤ z then fun b ↦ x (z.toNat + 1) (Sum.inr (l₀, b))
    else if _ : (-L : ℤ) ≤ z then fun b ↦ x 0 (Sum.inr (⟨(z + L).toNat, by omega⟩, b)) else 0
  have hu_nat : ∀ t : ℕ, u t = uNat t := fun t ↦ by
    dsimp only [u]; simp only [Int.natCast_nonneg, ↓reduceDIte, Int.toNat_natCast]
  have hx_eq : ∀ t : ℕ, x t = arxState u y t := by
    intro t; induction t with
    | zero =>
        ext (⟨k, a⟩ | ⟨l, b⟩)
        · rw [arxState_inl]
          have hz_neg : ¬ (0 ≤ ((0 : ℕ) : ℤ) - (M : ℤ) + (k : ℤ)) := by omega
          have hz_ge : (-M : ℤ) ≤ ((0 : ℕ) : ℤ) - (M : ℤ) + (k : ℤ) := by omega
          have hk_eq : (⟨((((0 : ℕ) : ℤ) - (M : ℤ) + (k : ℤ)) + M).toNat, by omega⟩ : Fin M) =
              k := Fin.ext (by dsimp; omega)
          dsimp only [u]; simp only [hz_neg, ↓reduceDIte, hz_ge, hk_eq]
        · rw [arxState_inr]
          have hz_neg : ¬ (0 ≤ ((0 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ)) := by omega
          have hz_ge : (-L : ℤ) ≤ ((0 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ) := by omega
          have hl_eq : (⟨((((0 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ)) + L).toNat, by omega⟩ : Fin L) =
              l := Fin.ext (by dsimp; omega)
          dsimp only [y]; simp only [hz_neg, ↓reduceDIte, hz_ge, hl_eq]
    | succ t ih =>
        have hstep := hx t
        rw [arxToSS_fst, arxToSS_snd, ih, show uNat t = fun a' ↦ u t a' from
          funext fun a' ↦ (hu_nat t ▸ rfl)] at hstep
        ext (⟨k, a⟩ | ⟨l, b⟩)
        · have hrow := congrFun hstep (Sum.inl (k, a))
          rwa [Pi.add_apply, arx_mulVec_add_mulVec_inl, arxNoiseLift_inl, add_zero] at hrow
        · by_cases hl : (l : ℕ) + 1 < L
          · have hrow := congrFun hstep (Sum.inr (l, b))
            rwa [Pi.add_apply, arx_mulVec_add_mulVec_inr_lt P Q u y t hl, arxNoiseLift_inr,
              ite_eq_right (by omega), add_zero] at hrow
          · have hl_eq : l = l₀ := Fin.ext (by dsimp [l₀]; omega)
            have hl' : (l : ℕ) + 1 = L := by omega
            have hz : ((t + 1 : ℕ) : ℤ) - (L : ℤ) + (l : ℤ) = (t : ℤ) := by omega
            have hy_t : y t b = x (t + 1) (Sum.inr (l₀, b)) := by
              dsimp only [y]; simp only [Int.natCast_nonneg, ↓reduceDIte, Int.toNat_natCast]
            rw [arxState_inr, hz, hy_t, hl_eq]
  refine ⟨u, y, hu_nat, hx_eq, ?_⟩
  rw [isARXTrajectory_iff_isTrajectory hL, isTrajectory_def]
  exact ⟨fun t ↦ arxNoiseLift (v t), fun t ↦ by rw [euclidNorm_arxNoiseLift hL]; exact hv t,
    fun t ↦ by have hstep := hx t; rwa [← hx_eq (t + 1), ← hx_eq t, hu_nat t]⟩

/-- ARX trajectories induce state-space datasets in `restrictedBehavior` (`i-o.tex:77`). -/
theorem arxWindow_mem_restrictedBehavior {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hL : 0 < L) {P : Matrix p (Fin L × p) ℝ} {Q : Matrix p (Fin (M + 1) × m) ℝ}
    {ε : ℝ} {u : ℤ → m → ℝ} {y : ℤ → p → ℝ} (harx : IsARXTrajectory P Q ε u y) (T : ℕ) :
    ((fun t : Fin T ↦ u t), (fun t : Fin (T + 1) ↦ arxState u y t)) ∈
      restrictedBehavior (arxToSS (P, Q)).1 (arxToSS (P, Q)).2 ε T := by
  obtain ⟨v, hv, hy⟩ := harx; have hε : 0 ≤ ε := (euclidNorm_nonneg _).trans (hv 0)
  rw [mem_restrictedBehavior_iff hε]
  exact ⟨fun t ↦ arxNoiseLift (v t), fun t ↦ by rw [euclidNorm_arxNoiseLift hL]; exact hv t,
    fun t ↦ by simpa [arxToSS_fst, arxToSS_snd, Fin.val_succ, Fin.val_castSucc] using
      (arxState_succ_iff hL P Q u y (v t) t).mp (hy t)⟩

/-- Finite-horizon ARX consistency set over `[0, T - 1]` under noise bound `ε`. -/
def arxConsistentSystems {m p : Type*} [Fintype m] [Fintype p] {M L : ℕ}
    (ε : ℝ) (T : ℕ) (u : ℤ → m → ℝ) (y : ℤ → p → ℝ) :
    Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ) :=
  {pq | ∃ v : Fin T → p → ℝ, (∀ t : Fin T, euclidNorm (v t) ≤ ε) ∧
    (∀ t : Fin T, y t = arxStepOutput pq.1 pq.2 u y t + v t)}

@[simp] theorem mem_arxConsistentSystems_iff {m p : Type*} [Fintype m] [Fintype p] {M L : ℕ}
    {ε : ℝ} {T : ℕ} {u : ℤ → m → ℝ} {y : ℤ → p → ℝ}
    {pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ} :
    pq ∈ arxConsistentSystems ε T u y ↔
      ∃ v : Fin T → p → ℝ, (∀ t : Fin T, euclidNorm (v t) ≤ ε) ∧
        (∀ t : Fin T, y t = arxStepOutput pq.1 pq.2 u y t + v t) := by rfl

/-- Every ARX-consistent system lifts under `arxToSS` into `consistentSystems` (`i-o.tex:77`). -/
theorem arxToSS_mem_consistentSystems_of_mem_arxConsistentSystems
    {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p] {M L : ℕ} (hL : 0 < L)
    {ε : ℝ} (hε : 0 ≤ ε) {T : ℕ} {u : ℤ → m → ℝ} {y : ℤ → p → ℝ}
    {pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ}
    (hpq : pq ∈ arxConsistentSystems ε T u y) :
    arxToSS pq ∈ consistentSystems ε T
      (fun t : Fin T ↦ u t) (fun t : Fin (T + 1) ↦ arxState u y t) := by
  rw [mem_arxConsistentSystems_iff] at hpq; obtain ⟨v, hv, hy⟩ := hpq
  rw [mem_consistentSystems_iff, mem_restrictedBehavior_iff hε]
  exact ⟨fun t ↦ arxNoiseLift (v t), fun t ↦ by rw [euclidNorm_arxNoiseLift hL]; exact hv t,
    fun t ↦ by simpa [arxToSS_fst, arxToSS_snd, Fin.val_succ, Fin.val_castSucc] using
      (arxState_succ_iff hL pq.1 pq.2 u y (v t) t).mp (hy t)⟩

/-- State-space universal input design applied to ARX systems (`i-o.tex:77`). -/
theorem arxUniversal_of_isUniversalInput {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ} (hL : 0 < L)
    {S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ)}
    {ε ρ : ℝ} (hε : 0 ≤ ε) {T : ℕ} {uBar : Fin T → m → ℝ}
    (huniv : IsUniversalInput (arxToSS (m := m) (p := p) (M := M) (L := L) '' S) ε ρ T uBar)
    {pq : Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ} (hpq : pq ∈ S)
    {u : ℤ → m → ℝ} {y : ℤ → p → ℝ} (harx : IsARXTrajectory pq.1 pq.2 ε u y)
    (hu : ∀ t : Fin T, u t = uBar t) :
    sysChebERadius (arxToSS (m := m) (p := p) (M := M) (L := L) ''
      (arxConsistentSystems ε T u y ∩ S)) ≤ ENNReal.ofReal ρ := by
  let xBar : Fin (T + 1) → ARXState m p M L → ℝ := fun t ↦ arxState u y t
  have hmem : (uBar, xBar) ∈ restrictedBehavior (arxToSS pq).1 (arxToSS pq).2 ε T := by
    have hwin := arxWindow_mem_restrictedBehavior hL harx T
    rwa [show (fun t : Fin T ↦ u t) = uBar from funext hu] at hwin
  have hinf := (isUniversalInput_iff.mp huniv) (arxToSS pq) (Set.mem_image_of_mem _ hpq) xBar hmem
  rw [isInformativeFor_iff] at hinf; refine le_trans (sysChebERadius_mono ?_) hinf
  rintro _ ⟨q, ⟨hq_cons, hq_S⟩, rfl⟩; refine ⟨?_, Set.mem_image_of_mem _ hq_S⟩
  have hcons := arxToSS_mem_consistentSystems_of_mem_arxConsistentSystems hL hε hq_cons
  rwa [show (fun t : Fin T ↦ u t) = uBar from funext hu] at hcons

end TrajectoryEquivalence

section TopologyAndMetric

private lemma not_mem_arxToSS_pert_B {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hM : 0 < M) (a₀ : m) (S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ))
    {A : Matrix (ARXState m p M L) (ARXState m p M L) ℝ} {B : Matrix (ARXState m p M L) m ℝ}
    (hAB : (A, B) ∈ arxToSS (m := m) (p := p) (M := M) (L := L) '' S) {c : ℝ} (hc : c ≠ 0) :
    (A, B + c • Matrix.single (Sum.inl (⟨M - 1, Nat.sub_lt hM one_pos⟩, a₀)) a₀ (1 : ℝ)) ∉
      arxToSS (m := m) (p := p) (M := M) (L := L) '' S := by
  let k₀ : Fin M := ⟨M - 1, Nat.sub_lt hM one_pos⟩
  let i₀ : ARXState m p M L := Sum.inl (k₀, a₀)
  have hk₀ : (k₀ : ℕ) + 1 = M := by dsimp [k₀]; omega
  rcases hAB with ⟨⟨P₀, Q₀⟩, _, hPQ₀⟩; rintro ⟨⟨P, Q⟩, _, hPQ⟩
  have hB0 : B i₀ a₀ = 1 := by
    simpa [i₀, hk₀] using (congrArg (fun q : _ × Matrix _ m ℝ ↦ q.2 i₀ a₀) hPQ₀).symm
  have hB1 : (B + c • Matrix.single i₀ a₀ (1 : ℝ)) i₀ a₀ = 1 := by
    simpa [i₀, k₀, hk₀] using (congrArg (fun q : _ × Matrix _ m ℝ ↦ q.2 i₀ a₀) hPQ).symm
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply_same, mul_one,
    hB0] at hB1
  exact hc (by linarith)

private lemma not_mem_arxToSS_pert_A {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hL1 : 1 < L) (b₀ : p) (S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ))
    {A : Matrix (ARXState m p M L) (ARXState m p M L) ℝ} {B : Matrix (ARXState m p M L) m ℝ}
    (hAB : (A, B) ∈ arxToSS (m := m) (p := p) (M := M) (L := L) '' S) {c : ℝ} (hc : c ≠ 0) :
    (A + c • Matrix.single (Sum.inr (⟨0, by omega⟩, b₀)) (Sum.inr (⟨0, by omega⟩, b₀)) (1 : ℝ),
        B) ∉ arxToSS (m := m) (p := p) (M := M) (L := L) '' S := by
  let l₀ : Fin L := ⟨0, by omega⟩
  let i₀ : ARXState m p M L := Sum.inr (l₀, b₀)
  have hl₀_lt : (l₀ : ℕ) + 1 < L := by dsimp [l₀]; omega
  have hne : (l₀ : ℕ) ≠ (l₀ : ℕ) + 1 := by omega
  rcases hAB with ⟨⟨P₀, Q₀⟩, _, hPQ₀⟩; rintro ⟨⟨P, Q⟩, _, hPQ⟩
  have hA0 : A i₀ i₀ = 0 := by
    simpa [i₀, hl₀_lt, hne] using (congrArg (fun q : Matrix _ _ ℝ × _ ↦ q.1 i₀ i₀) hPQ₀).symm
  have hA1 : (A + c • Matrix.single i₀ i₀ (1 : ℝ)) i₀ i₀ = 0 := by
    simpa [i₀, l₀, hl₀_lt, hne] using (congrArg (fun q : Matrix _ _ ℝ × _ ↦ q.1 i₀ i₀) hPQ).symm
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply_same, mul_one,
    hA0] at hA1
  exact hc (by linarith)

/-- Non-openness of the lifted ARX prior-knowledge set (`i-o.tex:77`): whenever
`(0 < M ∧ Nonempty m) ∨ (1 < L ∧ Nonempty p)`, `arxToSS '' S` has empty interior. -/
theorem interior_arxToSS_image_eq_empty {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hdim : (0 < M ∧ Nonempty m) ∨ (1 < L ∧ Nonempty p))
    (S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ)) :
    interior (arxToSS (m := m) (p := p) (M := M) (L := L) '' S) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨A, B⟩ hab ↦ ?_
  have hnhds := mem_interior_iff_mem_nhds.mp hab; have hAB := interior_subset hab
  rcases hdim with ⟨hM, ⟨a₀⟩⟩ | ⟨hL1, ⟨b₀⟩⟩
  · let i₀ : ARXState m p M L := Sum.inl (⟨M - 1, Nat.sub_lt hM one_pos⟩, a₀)
    let f : ℝ → Matrix (ARXState m p M L) (ARXState m p M L) ℝ ×
        Matrix (ARXState m p M L) m ℝ := fun c ↦ (A, B + c • Matrix.single i₀ a₀ (1 : ℝ))
    have hf : Continuous f := Continuous.prodMk continuous_const (continuous_pi fun _ ↦
      continuous_pi fun _ ↦ continuous_const.add (continuous_id.mul continuous_const))
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
      ((hf.continuousAt (x := 0)).preimage_mem_nhds (by rwa [show f 0 = (A, B) by simp [f]]))
    exact not_mem_arxToSS_pert_B hM a₀ S hAB (c := r / 2) (by positivity)
      (hr_ball (show r / 2 ∈ Metric.ball 0 r by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
        linarith))
  · let i₀ : ARXState m p M L := Sum.inr (⟨0, by omega⟩, b₀)
    let f : ℝ → Matrix (ARXState m p M L) (ARXState m p M L) ℝ ×
        Matrix (ARXState m p M L) m ℝ := fun c ↦ (A + c • Matrix.single i₀ i₀ (1 : ℝ), B)
    have hf : Continuous f := Continuous.prodMk (continuous_pi fun _ ↦ continuous_pi fun _ ↦
      continuous_const.add (continuous_id.mul continuous_const)) continuous_const
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
      ((hf.continuousAt (x := 0)).preimage_mem_nhds (by rwa [show f 0 = (A, B) by simp [f]]))
    exact not_mem_arxToSS_pert_A hL1 b₀ S hAB (c := r / 2) (by positivity)
      (hr_ball (show r / 2 ∈ Metric.ball 0 r by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
        linarith))

/-- Nonempty `arxToSS '' S` is not open under `(0 < M ∧ Nonempty m) ∨ (1 < L ∧ Nonempty p)`. -/
theorem not_isOpen_arxToSS_image {m p : Type*} [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hdim : (0 < M ∧ Nonempty m) ∨ (1 < L ∧ Nonempty p))
    {S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ)} (hS : S.Nonempty) :
    ¬ IsOpen (arxToSS (m := m) (p := p) (M := M) (L := L) '' S) := by
  intro hopen; have hint := interior_arxToSS_image_eq_empty hdim S
  rw [hopen.interior_eq] at hint; obtain ⟨pq, hpq⟩ := hS
  have hmem : arxToSS (m := m) (p := p) (M := M) (L := L) pq ∈ (∅ : Set _) := by
    rw [← hint]; exact Set.mem_image_of_mem _ hpq
  exact hmem

private lemma pairSpectralNorm_fromCols_single_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (r : ℝ) (hr : 0 ≤ r) (i₀ : n) (j₀ : n ⊕ m) :
    Matrix.spectralNorm (r • Matrix.single i₀ j₀ (1 : ℝ)) ≤ r := by
  rw [spectralNorm_le_iff_euclidNorm hr]; intro z
  have hrow (i : n) : ((r • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) i =
      if i = i₀ then r * z j₀ else 0 := by
    by_cases hi : i = i₀
    · subst hi; rcases j₀ with j₀ | j₀ <;> simp [Matrix.mulVec, dotProduct, Matrix.single]
    · have hne : i₀ ≠ i := Ne.symm hi
      rcases j₀ with j₀ | j₀ <;>
        simp [Matrix.mulVec, dotProduct, Matrix.single, hi, hne]
  rw [euclidNorm_def, euclidNorm_def]
  have hdot : ((r • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) ⬝ᵥ
      ((r • Matrix.single i₀ j₀ (1 : ℝ)) *ᵥ z) ≤ (r * √(z ⬝ᵥ z)) ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single i₀ _ (fun h ↦ absurd (Finset.mem_univ _) h)]
    · have hz : z j₀ * z j₀ ≤ √(z ⬝ᵥ z) ^ 2 := by
        rw [Real.sq_sqrt (by rw [dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _),
          dotProduct]
        exact Finset.single_le_sum (f := fun j ↦ z j * z j)
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀)
      simp only [hrow, ↓reduceIte]; nlinarith [sq_nonneg r]
    · intro i _ hne; simp only [hrow, hne, ↓reduceIte, mul_zero]
  exact (Real.sqrt_le_sqrt hdot).trans_eq (Real.sqrt_sq (mul_nonneg hr (Real.sqrt_nonneg _)))

/-- Spectral-norm ball non-openness (`i-o.tex:77`): every point in `arxToSS '' S` admits
arbitrarily close pairs in `pairSpectralNorm` outside `arxToSS '' S`. -/
theorem exists_pairSpectralNorm_lt_not_mem_arxToSS {m p : Type*} [Fintype m] [Fintype p]
    [DecidableEq m] [DecidableEq p] {M L : ℕ}
    (hdim : (0 < M ∧ Nonempty m) ∨ (1 < L ∧ Nonempty p))
    (S : Set (Matrix p (Fin L × p) ℝ × Matrix p (Fin (M + 1) × m) ℝ))
    {A : Matrix (ARXState m p M L) (ARXState m p M L) ℝ}
    {B : Matrix (ARXState m p M L) m ℝ}
    (hAB : (A, B) ∈ arxToSS (m := m) (p := p) (M := M) (L := L) '' S) {r : ℝ} (hr : 0 < r) :
    ∃ A' B', pairSpectralNorm ((A', B') - (A, B)) < r ∧
      (A', B') ∉ arxToSS (m := m) (p := p) (M := M) (L := L) '' S := by
  rcases hdim with ⟨hM, ⟨a₀⟩⟩ | ⟨hL1, ⟨b₀⟩⟩
  · let i₀ : ARXState m p M L := Sum.inl (⟨M - 1, Nat.sub_lt hM one_pos⟩, a₀)
    refine ⟨A, B + (r / 2) • Matrix.single i₀ a₀ (1 : ℝ), ?_,
      not_mem_arxToSS_pert_B hM a₀ S hAB (by positivity)⟩
    have hfc : Matrix.fromCols (A - A) ((B + (r / 2) • Matrix.single i₀ a₀ (1 : ℝ)) - B) =
        (r / 2) • Matrix.single i₀ (Sum.inr a₀) (1 : ℝ) := by ext i (j | j) <;> simp [Matrix.single]
    rw [pairSpectralNorm_def, Prod.fst_sub, Prod.snd_sub, hfc]
    exact (pairSpectralNorm_fromCols_single_le (r / 2) (by positivity) i₀ (Sum.inr a₀)).trans_lt
      (by linarith)
  · let i₀ : ARXState m p M L := Sum.inr (⟨0, by omega⟩, b₀)
    refine ⟨A + (r / 2) • Matrix.single i₀ i₀ (1 : ℝ), B, ?_,
      not_mem_arxToSS_pert_A hL1 b₀ S hAB (by positivity)⟩
    have hfc : Matrix.fromCols ((A + (r / 2) • Matrix.single i₀ i₀ (1 : ℝ)) - A) (B - B) =
        (r / 2) • Matrix.single i₀ (Sum.inl i₀) (1 : ℝ) := by ext i (j | j) <;> simp [Matrix.single]
    rw [pairSpectralNorm_def, Prod.fst_sub, Prod.snd_sub, hfc]
    exact (pairSpectralNorm_fromCols_single_le (r / 2) (by positivity) i₀ (Sum.inl i₀)).trans_lt
      (by linarith)

end TopologyAndMetric

end Papers.arxiv_2607_00844
