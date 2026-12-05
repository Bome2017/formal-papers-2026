module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Enqvist-Pyk, "From Herbrand
   schemes to functional interpretation", arXiv:2603.14933, https://arxiv.org/abs/2603.14933.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14933.G1c

import Mathlib.Data.Finset.Max

/-!
# Proof Size, Regularity, Proof Substitution, and Closing Free Variables

This module formalizes the proof-theoretic operations on one-sided sequent proofs from Section 3
of Sebastian Enqvist-Pyk, *From Herbrand schemes to functional interpretation*
(`arXiv:2603.14933`, `main.tex:858-861`):

- `seqFreeVars`, `OneSidedProof.cast`, `OneSidedProof.size`, `OneSidedProof.eigenVars`,
  `OneSidedProof.freeVars`, and `OneSidedProof.IsRegular`.
- `OneSidedProof.substProof` (`p[t/α]`, `main.tex:860`), preserving proof size and regularity.
- `OneSidedProof.regularize` (WLOG regularity of one-sided proofs) and
  `OneSidedProof.closeFreeVars` (eliminating unused free variables in proofs of closed sequents).
-/

public section

namespace Papers.arxiv_2603_14933

universe u v

variable {L : FirstOrder.Language.{u, v}}

/-! ### Sequent Free Variables -/

/-- Free individual variables occurring in a list sequent. -/
@[expose]
def seqFreeVars (Γ : List (Formula L [])) : Finset ℕ :=
  Γ.foldr (fun A acc ↦ A.freeIndVars ∪ acc) ∅

/-- Membership characterization for `seqFreeVars`. -/
theorem mem_seqFreeVars {Γ : List (Formula L [])} {α : ℕ} :
    α ∈ seqFreeVars Γ ↔ ∃ A ∈ Γ, α ∈ A.freeIndVars := by
  induction Γ with
  | nil => simp [seqFreeVars]
  | cons A Γ ih =>
    simp only [seqFreeVars, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
    constructor
    · rintro (hA | hΓ)
      · exact ⟨A, Or.inl rfl, hA⟩
      · obtain ⟨B, hB, hα⟩ := ih.mp hΓ
        exact ⟨B, Or.inr hB, hα⟩
    · rintro ⟨B, rfl | hB, hα⟩
      · exact Or.inl hα
      · exact Or.inr (ih.mpr ⟨B, hB, hα⟩)

/-! ### Proof Size, Eigenvariables, Free Variables, Regularity, and Proof Substitution -/

/-- Transport a `OneSidedProof` along a definitional/propositional sequent equality. -/
@[expose]
def OneSidedProof.cast {Γ Δ : List (Formula L [])} (h : Γ = Δ) (p : OneSidedProof L Γ) :
    OneSidedProof L Δ :=
  h ▸ p

/-- Number of inference nodes in a `OneSidedProof` (preserved by proof substitution). -/
@[expose]
def OneSidedProof.size {Γ : List (Formula L [])} : OneSidedProof L Γ → ℕ
  | .lem _ => 1
  | .or₁ _ _ p => p.size + 1
  | .or₂ _ _ p => p.size + 1
  | .notOr _ _ p₁ p₂ => p₁.size + p₂.size + 1
  | .ex _ _ p => p.size + 1
  | .notEx _ _ _ _ p => p.size + 1
  | .contr _ p => p.size + 1
  | .weak _ p => p.size + 1
  | .notNot _ p => p.size + 1
  | .cut _ p₁ p₂ => p₁.size + p₂.size + 1
  | .exch _ _ p => p.size + 1

/-- Finset of all eigenvariables introduced by `¬∃` rules in a proof tree. -/
@[expose]
def OneSidedProof.eigenVars {Γ : List (Formula L [])} : OneSidedProof L Γ → Finset ℕ
  | .lem _ => ∅
  | .or₁ _ _ p => p.eigenVars
  | .or₂ _ _ p => p.eigenVars
  | .notOr _ _ p₁ p₂ => p₁.eigenVars ∪ p₂.eigenVars
  | .ex _ _ p => p.eigenVars
  | .notEx _ α _ _ p => insert α p.eigenVars
  | .contr _ p => p.eigenVars
  | .weak _ p => p.eigenVars
  | .notNot _ p => p.eigenVars
  | .cut _ p₁ p₂ => p₁.eigenVars ∪ p₂.eigenVars
  | .exch _ _ p => p.eigenVars

/-- Finset of all free (non-eigenvariable-bound) individual variables occurring in a proof tree. -/
@[expose]
def OneSidedProof.freeVars {Γ : List (Formula L [])} : OneSidedProof L Γ → Finset ℕ
  | .lem A => A.freeIndVars
  | .or₁ A B p => p.freeVars ∪ A.freeIndVars ∪ B.freeIndVars
  | .or₂ A B p => p.freeVars ∪ A.freeIndVars ∪ B.freeIndVars
  | .notOr A B p₁ p₂ => p₁.freeVars ∪ p₂.freeVars ∪ A.freeIndVars ∪ B.freeIndVars
  | .ex A t p => p.freeVars ∪ A.freeIndVars ∪ t.freeIndVars
  | .notEx A α _ _ p => p.freeVars.erase α ∪ A.freeIndVars
  | .contr A p => p.freeVars ∪ A.freeIndVars
  | .weak A p => p.freeVars ∪ A.freeIndVars
  | .notNot A p => p.freeVars ∪ A.freeIndVars
  | .cut A p₁ p₂ => p₁.freeVars ∪ p₂.freeVars ∪ A.freeIndVars
  | .exch _ _ p => p.freeVars

/-- Regularity predicate (`main.tex:860`): each eigenvariable is introduced by at most one `¬∃`
inference and never occurs free outside its subproof. -/
@[expose]
def OneSidedProof.IsRegular {Γ : List (Formula L [])} : OneSidedProof L Γ → Prop
  | .lem _ => True
  | .or₁ A B p => p.IsRegular ∧ Disjoint p.eigenVars (A.freeIndVars ∪ B.freeIndVars)
  | .or₂ A B p => p.IsRegular ∧ Disjoint p.eigenVars (A.freeIndVars ∪ B.freeIndVars)
  | .notOr A B p₁ p₂ =>
      p₁.IsRegular ∧ p₂.IsRegular ∧
      Disjoint p₁.eigenVars p₂.eigenVars ∧
      Disjoint p₁.eigenVars (p₂.freeVars ∪ A.freeIndVars ∪ B.freeIndVars) ∧
      Disjoint p₂.eigenVars (p₁.freeVars ∪ A.freeIndVars ∪ B.freeIndVars)
  | .ex A t p => p.IsRegular ∧ Disjoint p.eigenVars (A.freeIndVars ∪ t.freeIndVars)
  | .notEx A α _ _ p => p.IsRegular ∧ α ∉ p.eigenVars ∧ Disjoint p.eigenVars A.freeIndVars
  | .contr A p => p.IsRegular ∧ Disjoint p.eigenVars A.freeIndVars
  | .weak A p => p.IsRegular ∧ Disjoint p.eigenVars A.freeIndVars
  | .notNot A p => p.IsRegular ∧ Disjoint p.eigenVars A.freeIndVars
  | .cut A p₁ p₂ =>
      p₁.IsRegular ∧ p₂.IsRegular ∧
      Disjoint p₁.eigenVars p₂.eigenVars ∧
      Disjoint p₁.eigenVars (p₂.freeVars ∪ A.freeIndVars) ∧
      Disjoint p₂.eigenVars (p₁.freeVars ∪ A.freeIndVars)
  | .exch _ _ p => p.IsRegular

@[simp]
theorem OneSidedProof.cast_size {Γ Δ : List (Formula L [])} (h : Γ = Δ)
    (p : OneSidedProof L Γ) : (p.cast h).size = p.size := by
  cases h; rfl

@[simp]
theorem OneSidedProof.cast_eigenVars {Γ Δ : List (Formula L [])} (h : Γ = Δ)
    (p : OneSidedProof L Γ) : (p.cast h).eigenVars = p.eigenVars := by
  cases h; rfl

@[simp]
theorem OneSidedProof.cast_freeVars {Γ Δ : List (Formula L [])} (h : Γ = Δ)
    (p : OneSidedProof L Γ) : (p.cast h).freeVars = p.freeVars := by
  cases h; rfl

@[simp]
theorem OneSidedProof.cast_isRegular {Γ Δ : List (Formula L [])} (h : Γ = Δ)
    (p : OneSidedProof L Γ) : (p.cast h).IsRegular ↔ p.IsRegular := by
  cases h; rfl

/-- In any regular proof, the eigenvariables are disjoint from the proof's free variables. -/
theorem OneSidedProof.disjoint_eigenVars_freeVars {Γ : List (Formula L [])}
    {p : OneSidedProof L Γ} (hreg : p.IsRegular) :
    Disjoint p.eigenVars p.freeVars := by
  induction p with
  | lem _ => simp [OneSidedProof.eigenVars]
  | or₁ A B p ih =>
    rcases hreg with ⟨hr, hd⟩
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars, Finset.union_assoc]
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | or₂ A B p ih =>
    rcases hreg with ⟨hr, hd⟩
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars, Finset.union_assoc]
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | notOr A B p₁ p₂ ih₁ ih₂ =>
    rcases hreg with ⟨hr₁, hr₂, _, hd₁, hd₂⟩
    have h1 := ih₁ hr₁
    have h2 := ih₂ hr₂
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars]
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
      simp only [Finset.mem_union] at hmem
      rcases hmem with ((h | h) | h) | h
      · exact Finset.disjoint_left.mp h1 hx h
      · exact Finset.disjoint_left.mp hd₁ hx (by simp [h])
      · exact Finset.disjoint_left.mp hd₁ hx (by simp [h])
      · exact Finset.disjoint_left.mp hd₁ hx (by simp [h])
    · refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
      simp only [Finset.mem_union] at hmem
      rcases hmem with ((h | h) | h) | h
      · exact Finset.disjoint_left.mp hd₂ hx (by simp [h])
      · exact Finset.disjoint_left.mp h2 hx h
      · exact Finset.disjoint_left.mp hd₂ hx (by simp [h])
      · exact Finset.disjoint_left.mp hd₂ hx (by simp [h])
  | ex A t p ih =>
    rcases hreg with ⟨hr, hd⟩
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars, Finset.union_assoc]
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | notEx A α _ hA p ih =>
    rcases hreg with ⟨hr, _, hd⟩
    have hp := ih hr
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars]
    refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hx hmem
    rcases hx with rfl | hx
    · rcases hmem with ⟨hne, _⟩ | hA'
      · exact hne rfl
      · exact hA hA'
    · rcases hmem with ⟨_, hp'⟩ | hA'
      · exact Finset.disjoint_left.mp hp hx hp'
      · exact Finset.disjoint_left.mp hd hx hA'
  | contr A p ih =>
    rcases hreg with ⟨hr, hd⟩
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | weak A p ih =>
    rcases hreg with ⟨hr, hd⟩
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | notNot A p ih =>
    rcases hreg with ⟨hr, hd⟩
    exact Finset.disjoint_union_right.mpr ⟨ih hr, hd⟩
  | cut A p₁ p₂ ih₁ ih₂ =>
    rcases hreg with ⟨hr₁, hr₂, _, hd₁, hd₂⟩
    have h1 := ih₁ hr₁
    have h2 := ih₂ hr₂
    rw [OneSidedProof.eigenVars, OneSidedProof.freeVars]
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact Finset.disjoint_left.mp h1 hx h
      · exact Finset.disjoint_left.mp hd₁ hx (by simp [h])
      · exact Finset.disjoint_left.mp hd₁ hx (by simp [h])
    · refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact Finset.disjoint_left.mp hd₂ hx (by simp [h])
      · exact Finset.disjoint_left.mp h2 hx h
      · exact Finset.disjoint_left.mp hd₂ hx (by simp [h])
  | exch _ _ p ih => exact ih hreg

/-- Every free individual variable in the conclusion sequent belongs to `p.freeVars`. -/
theorem OneSidedProof.seqFreeVars_subset_freeVars {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) : seqFreeVars Γ ⊆ p.freeVars := by
  induction p with
  | lem A =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨B, hB, hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;> simpa [OneSidedProof.freeVars] using hx
  | @or₁ Γ A B p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp only [Formula.freeIndVars_or, Finset.mem_union] at hx
      simp [OneSidedProof.freeVars, hx]
  | @or₂ Γ A B p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp only [Formula.freeIndVars_or, Finset.mem_union] at hx
      simp [OneSidedProof.freeVars, hx]
  | @notOr Γ Δ A B p₁ p₂ ih₁ ih₂ =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with (hC | hC) | rfl
    · have := ih₁ (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · have := ih₂ (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp only [Formula.freeIndVars_not, Formula.freeIndVars_or, Finset.mem_union] at hx
      simp [OneSidedProof.freeVars, hx]
  | @ex Γ A t p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp only [Formula.freeIndVars_ex] at hx
      simp [OneSidedProof.freeVars, hx]
  | @notEx Γ A α hΓ hA p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have hne : x ≠ α := fun h ↦ hΓ C hC (h ▸ hx)
      have hp := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp⟩)
    · exact Finset.mem_union_right _ hx
  | @contr Γ A p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp [OneSidedProof.freeVars, hx]
  | @weak Γ A p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp [OneSidedProof.freeVars, hx]
  | @notNot Γ A p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · have := ih (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · simp only [Formula.freeIndVars_not] at hx
      exact Finset.mem_union_right _ hx
  | @cut Γ Δ A p₁ p₂ ih₁ ih₂ =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    simp only [List.mem_append] at hC
    rcases hC with hC | hC
    · have := ih₁ (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
    · have := ih₂ (mem_seqFreeVars.mpr ⟨C, List.mem_append_left _ hC, hx⟩)
      simp [OneSidedProof.freeVars, this]
  | @exch Γ Δ σ hσ p ih =>
    intro x hx
    rw [mem_seqFreeVars] at hx
    rcases hx with ⟨C, hC, hx⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hC
    have hmem : Δ[j] ∈ Γ := by
      let jf : Fin Δ.length := ⟨j, hj⟩
      have h' : Δ[jf] = Γ[σ.symm jf] := by
        simpa only [σ.apply_symm_apply] using hσ (σ.symm jf)
      change Δ[jf] ∈ Γ
      rw [h']
      exact List.getElem_mem _
    exact ih (mem_seqFreeVars.mpr ⟨Δ[j], hmem, hx⟩)

private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  simpa using List.map_congr_left h

/-- Substitute `t : Term L [] .iota` for the individual variable `β : ℕ` throughout a proof
(`p[t/β]`, `main.tex:860`), assuming no eigenvariable of `p` occurs free in `t`. -/
@[expose]
def OneSidedProof.substProof {Γ : List (Formula L [])} :
    (p : OneSidedProof L Γ) → (t : Term L [] .iota) → (β : ℕ) →
    (∀ α ∈ p.eigenVars, α ∉ t.freeIndVars) →
    OneSidedProof L (Γ.map (fun A ↦ A.substInd t β))
  | .lem A, t, β, _ => .lem (A.substInd t β)
  | @OneSidedProof.or₁ _ Γ A B p, t, β, h =>
    let q := p.substProof t β h
    ((OneSidedProof.or₁ (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t β) (B.substInd t β)
      (q.cast (by simp))).cast (by simp))
  | @OneSidedProof.or₂ _ Γ A B p, t, β, h =>
    let q := p.substProof t β h
    ((OneSidedProof.or₂ (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t β) (B.substInd t β)
      (q.cast (by simp))).cast (by simp))
  | @OneSidedProof.notOr _ Γ Δ A B p₁ p₂, t, β, h =>
    let q₁ := p₁.substProof t β (fun α hα ↦ h α (Finset.mem_union_left _ hα))
    let q₂ := p₂.substProof t β (fun α hα ↦ h α (Finset.mem_union_right _ hα))
    ((OneSidedProof.notOr
      (Γ := Γ.map (fun C ↦ C.substInd t β)) (Δ := Δ.map (fun C ↦ C.substInd t β))
      (A.substInd t β) (B.substInd t β)
      (q₁.cast (by simp))
      (q₂.cast (by simp))).cast
      (by simp [List.map_append]))
  | @OneSidedProof.ex _ Γ A s p, t, β, h =>
    let q := p.substProof t β h
    have hsub : (A.subst0 s).substInd t β = (A.substInd t.weaken β).subst0 (s.substInd t β) :=
      Formula.substInd_subst0 A s t β
    ((OneSidedProof.ex (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t.weaken β) (s.substInd t β)
      (q.cast (by simp [hsub]))).cast (by simp))
  | @OneSidedProof.notEx _ Γ A α hΓ hA p, t, β, h =>
    if hαβ : α = β then
      have heq : Γ ++ [A.ex.not] = (Γ ++ [A.ex.not]).map (fun B ↦ B.substInd t β) := by
        subst hαβ
        rw [List.map_append, List.map_singleton]
        have h1 : Γ.map (fun B ↦ B.substInd t α) = Γ :=
          list_map_eq_self (fun B hB ↦ Formula.substInd_not_mem B t α (hΓ B hB))
        have h2 : A.ex.not.substInd t α = A.ex.not :=
          Formula.substInd_not_mem A.ex.not t α hA
        rw [h1, h2]
      (OneSidedProof.notEx A α hΓ hA p).cast heq
    else
      have hαt : α ∉ t.freeIndVars := h α (Finset.mem_insert_self α p.eigenVars)
      let q := p.substProof t β (fun γ hγ ↦ h γ (Finset.mem_insert_of_mem hγ))
      have hsub : ((A.subst0 (.fvar α)).not).substInd t β =
          ((A.substInd t.weaken β).subst0 (.fvar α)).not := by
        simp [Formula.substInd_subst0_fvar_ne A t α β hαβ]
      have hΓ' : ∀ B ∈ Γ.map (fun C ↦ C.substInd t β), α ∉ B.freeIndVars := by
        intro B hB hαB
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
        rcases Finset.mem_union.mp (Formula.freeIndVars_substInd_subset C t β hαB) with h1 | h2
        · exact hΓ C hC (Finset.mem_erase.mp h1).2
        · exact hαt h2
      have hA' : α ∉ (A.substInd t.weaken β).ex.freeIndVars := by
        intro hαA
        rcases Finset.mem_union.mp
            (Formula.freeIndVars_substInd_subset A t.weaken β hαA) with h1 | h2
        · exact hA (Finset.mem_erase.mp h1).2
        · exact hαt (by simpa using h2)
      ((OneSidedProof.notEx (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t.weaken β) α hΓ' hA'
        (q.cast (by simp [hsub]))).cast (by simp))
  | @OneSidedProof.contr _ Γ A p, t, β, h =>
    let q := p.substProof t β h
    ((OneSidedProof.contr (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t β) (q.cast (by simp))).cast (by simp))
  | @OneSidedProof.weak _ Γ A p, t, β, h =>
    let q := p.substProof t β h
    ((OneSidedProof.weak (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t β) q).cast (by simp))
  | @OneSidedProof.notNot _ Γ A p, t, β, h =>
    let q := p.substProof t β h
    ((OneSidedProof.notNot (Γ := Γ.map (fun C ↦ C.substInd t β))
      (A.substInd t β)
      (q.cast (by simp))).cast (by simp))
  | @OneSidedProof.cut _ Γ Δ A p₁ p₂, t, β, h =>
    let q₁ := p₁.substProof t β (fun α hα ↦ h α (Finset.mem_union_left _ hα))
    let q₂ := p₂.substProof t β (fun α hα ↦ h α (Finset.mem_union_right _ hα))
    ((OneSidedProof.cut
      (Γ := Γ.map (fun C ↦ C.substInd t β)) (Δ := Δ.map (fun C ↦ C.substInd t β))
      (A.substInd t β)
      (q₁.cast (by simp)) (q₂.cast (by simp))).cast
      (by simp [List.map_append]))
  | @OneSidedProof.exch _ Γ Δ σ hσ p, t, β, h =>
    let q := p.substProof t β h
    let eΓ : Fin (Γ.map (fun A ↦ A.substInd t β)).length ≃ Fin Γ.length :=
      finCongr (List.length_map _)
    let eΔ : Fin Δ.length ≃ Fin (Δ.map (fun A ↦ A.substInd t β)).length :=
      finCongr (List.length_map _).symm
    let σ' := (eΓ.trans σ).trans eΔ
    have hσ' : ∀ i : Fin (Γ.map (fun A ↦ A.substInd t β)).length,
        (Δ.map (fun A ↦ A.substInd t β))[σ' i] = (Γ.map (fun A ↦ A.substInd t β))[i] := by
      intro i
      change (Δ.map (fun A ↦ A.substInd t β))[(σ' i).val] =
        (Γ.map (fun A ↦ A.substInd t β))[i.val]
      rw [List.getElem_map, List.getElem_map]
      exact congrArg (fun A ↦ A.substInd t β) (hσ (eΓ i))
    OneSidedProof.exch σ' hσ' q

/-- `substProof` preserves proof size. -/
@[simp]
theorem OneSidedProof.substProof_size {Γ : List (Formula L [])} (p : OneSidedProof L Γ)
    (t : Term L [] .iota) (β : ℕ) (h : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars) :
    (p.substProof t β h).size = p.size := by
  induction p with
  | lem _ => rfl
  | or₁ _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | or₂ _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | notOr _ _ p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_size, OneSidedProof.size]
    rw [ih₁, ih₂]
  | ex _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | notEx A α hΓ hA p ih =>
    simp only [OneSidedProof.substProof]
    split_ifs
    · simp
    · simp only [OneSidedProof.cast_size, OneSidedProof.size]; rw [ih]
  | contr _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | weak _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | notNot _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h
  | cut _ p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_size, OneSidedProof.size]
    rw [ih₁, ih₂]
  | exch _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.size] using ih h

/-- `substProof` preserves the set of eigenvariables. -/
@[simp]
theorem OneSidedProof.substProof_eigenVars {Γ : List (Formula L [])} (p : OneSidedProof L Γ)
    (t : Term L [] .iota) (β : ℕ) (h : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars) :
    (p.substProof t β h).eigenVars = p.eigenVars := by
  induction p with
  | lem _ => rfl
  | or₁ _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | or₂ _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | notOr _ _ p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_eigenVars, OneSidedProof.eigenVars]
    rw [ih₁, ih₂]
  | ex _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | notEx A α hΓ hA p ih =>
    simp only [OneSidedProof.substProof]
    split_ifs
    · simp
    · simp only [OneSidedProof.cast_eigenVars, OneSidedProof.eigenVars]; rw [ih]
  | contr _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | weak _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | notNot _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h
  | cut _ p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_eigenVars, OneSidedProof.eigenVars]
    rw [ih₁, ih₂]
  | exch _ _ p ih => simpa [OneSidedProof.substProof, OneSidedProof.eigenVars] using ih h

private theorem subset_erase_union_of_subset {s s' u t : Finset ℕ} {β : ℕ}
    (h1 : s ⊆ s'.erase β ∪ t) (h2 : s' ⊆ u) : s ⊆ u.erase β ∪ t := by
  intro x hx
  rcases Finset.mem_union.mp (h1 hx) with ha | hb
  · rw [Finset.mem_erase] at ha
    exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha.1, h2 ha.2⟩)
  · exact Finset.mem_union_right _ hb

private theorem disjoint_of_subset_erase_union {e s s' t : Finset ℕ} {β : ℕ}
    (hs : s ⊆ s'.erase β ∪ t) (hd1 : Disjoint e s') (hd2 : ∀ α ∈ e, α ∉ t) :
    Disjoint e s := by
  refine Finset.disjoint_left.mpr (fun x hx hmem ↦ ?_)
  rcases Finset.mem_union.mp (hs hmem) with ha | hb
  · exact Finset.disjoint_left.mp hd1 hx (Finset.mem_erase.mp ha).2
  · exact hd2 x hx hb

private theorem disjoint_of_ge_lt {e s : Finset ℕ} {n : ℕ}
    (he : ∀ α ∈ e, n ≤ α) (hs : ∀ α ∈ s, α < n) : Disjoint e s := by
  refine Finset.disjoint_left.mpr (fun α h1 h2 ↦ ?_)
  have := he α h1; have := hs α h2; omega

/-- Upper bound on the free variables of `p.substProof t β h`. -/
theorem OneSidedProof.substProof_freeVars_subset {Γ : List (Formula L [])}
    (p : OneSidedProof L Γ) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars) :
    (p.substProof t β h).freeVars ⊆ (p.freeVars.erase β) ∪ t.freeIndVars := by
  induction p with
  | lem A => exact Formula.freeIndVars_substInd_subset A t β
  | or₁ A B p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset B t β)
        (by intro x hx; simp [hx])⟩
  | or₂ A B p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset B t β)
        (by intro x hx; simp [hx])⟩
  | notOr A B p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨⟨⟨subset_erase_union_of_subset (ih₁ _) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (ih₂ _) (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset B t β)
        (by intro x hx; simp [hx])⟩
  | ex A s p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    have hA : (A.substInd t.weaken β).freeIndVars ⊆ A.freeIndVars.erase β ∪ t.freeIndVars := by
      simpa using Formula.freeIndVars_substInd_subset A t.weaken β
    exact ⟨⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset hA (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Term.freeIndVars_substInd_subset s t β)
        (by intro x hx; simp [hx])⟩
  | notEx A α hΓ hA p ih =>
    intro x hx
    simp only [OneSidedProof.substProof] at hx
    split_ifs at hx with hαβ
    · subst hαβ
      simp only [OneSidedProof.cast_freeVars, OneSidedProof.freeVars, Finset.mem_union,
        Finset.mem_erase] at hx ⊢
      rcases hx with ⟨hne, hp⟩ | hA'
      · exact Or.inl ⟨hne, Or.inl ⟨hne, hp⟩⟩
      · exact Or.inl ⟨fun heq ↦ hA (heq ▸ hA'), Or.inr hA'⟩
    · simp only [OneSidedProof.cast_freeVars, OneSidedProof.freeVars, Finset.mem_union,
        Finset.mem_erase] at hx ⊢
      rcases hx with ⟨hneα, hp⟩ | hA'
      · rcases Finset.mem_union.mp (ih _ hp) with h1 | h2
        · rw [Finset.mem_erase] at h1; exact Or.inl ⟨h1.1, Or.inl ⟨hneα, h1.2⟩⟩
        · exact Or.inr h2
      · rcases Finset.mem_union.mp
            (Formula.freeIndVars_substInd_subset A t.weaken β hA') with h1 | h2
        · rw [Finset.mem_erase] at h1; exact Or.inl ⟨h1.1, Or.inr h1.2⟩
        · exact Or.inr (by simpa using h2)
  | contr A p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩
  | weak A p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩
  | notNot A p ih =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨subset_erase_union_of_subset (ih h) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩
  | cut A p₁ p₂ ih₁ ih₂ =>
    simp only [OneSidedProof.substProof, OneSidedProof.cast_freeVars, OneSidedProof.freeVars,
      Finset.union_subset_iff]
    exact ⟨⟨subset_erase_union_of_subset (ih₁ _) (by intro x hx; simp [hx]),
      subset_erase_union_of_subset (ih₂ _) (by intro x hx; simp [hx])⟩,
      subset_erase_union_of_subset (Formula.freeIndVars_substInd_subset A t β)
        (by intro x hx; simp [hx])⟩
  | exch _ _ p ih => exact ih h

/-- `substProof` preserves regularity whenever `t` contains no eigenvariables of `p`. -/
theorem OneSidedProof.substProof_isRegular {Γ : List (Formula L [])} {p : OneSidedProof L Γ}
    (hreg : p.IsRegular) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ p.eigenVars, α ∉ t.freeIndVars) :
    (p.substProof t β h).IsRegular := by
  induction p with
  | lem _ => trivial
  | or₁ A B p ih =>
    rcases hreg with ⟨hr, hd⟩
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars, Finset.disjoint_union_right]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h,
      disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β)
        (Finset.disjoint_union_right.mp hd).1 h,
      disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset B t β)
        (Finset.disjoint_union_right.mp hd).2 h⟩
  | or₂ A B p ih =>
    rcases hreg with ⟨hr, hd⟩
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars, Finset.disjoint_union_right]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h,
      disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β)
        (Finset.disjoint_union_right.mp hd).1 h,
      disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset B t β)
        (Finset.disjoint_union_right.mp hd).2 h⟩
  | notOr A B p₁ p₂ ih₁ ih₂ =>
    rcases hreg with ⟨hr₁, hr₂, hd12, hd₁, hd₂⟩
    have h1 : ∀ α ∈ p₁.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ h α (Finset.mem_union_left _ hα)
    have h2 : ∀ α ∈ p₂.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ h α (Finset.mem_union_right _ hα)
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars, OneSidedProof.cast_freeVars, OneSidedProof.substProof_eigenVars,
      Finset.disjoint_union_right] at hd₁ hd₂ ⊢
    exact ⟨ih₁ hr₁ h1, ih₂ hr₂ h2, hd12,
      ⟨⟨disjoint_of_subset_erase_union (p₂.substProof_freeVars_subset t β h2) hd₁.1.1 h1,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd₁.1.2 h1⟩,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset B t β) hd₁.2 h1⟩,
      ⟨⟨disjoint_of_subset_erase_union (p₁.substProof_freeVars_subset t β h1) hd₂.1.1 h2,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd₂.1.2 h2⟩,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset B t β) hd₂.2 h2⟩⟩
  | ex A s p ih =>
    rcases hreg with ⟨hr, hd⟩
    have hA : (A.substInd t.weaken β).freeIndVars ⊆ A.freeIndVars.erase β ∪ t.freeIndVars := by
      simpa using Formula.freeIndVars_substInd_subset A t.weaken β
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars, Finset.disjoint_union_right]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h,
      disjoint_of_subset_erase_union hA (Finset.disjoint_union_right.mp hd).1 h,
      disjoint_of_subset_erase_union (Term.freeIndVars_substInd_subset s t β)
        (Finset.disjoint_union_right.mp hd).2 h⟩
  | notEx A α hΓ hA p ih =>
    rcases hreg with ⟨hr, hαp, hd⟩
    simp only [OneSidedProof.substProof]
    split_ifs
    · rw [OneSidedProof.cast_isRegular]; exact ⟨hr, hαp, hd⟩
    · have hp : ∀ γ ∈ p.eigenVars, γ ∉ t.freeIndVars :=
        fun γ hγ ↦ h γ (Finset.mem_insert_of_mem hγ)
      have hAsub : (A.substInd t.weaken β).freeIndVars ⊆ A.freeIndVars.erase β ∪ t.freeIndVars := by
        simpa using Formula.freeIndVars_substInd_subset A t.weaken β
      simp only [OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
        OneSidedProof.cast_eigenVars, OneSidedProof.substProof_eigenVars]
      exact ⟨ih hr hp, hαp, disjoint_of_subset_erase_union hAsub hd hp⟩
  | contr A p ih =>
    rcases hreg with ⟨hr, hd⟩
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h, disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd h⟩
  | weak A p ih =>
    rcases hreg with ⟨hr, hd⟩
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h, disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd h⟩
  | notNot A p ih =>
    rcases hreg with ⟨hr, hd⟩
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars]
    rw [p.substProof_eigenVars t β h]
    exact ⟨ih hr h, disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd h⟩
  | cut A p₁ p₂ ih₁ ih₂ =>
    rcases hreg with ⟨hr₁, hr₂, hd12, hd₁, hd₂⟩
    have h1 : ∀ α ∈ p₁.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ h α (Finset.mem_union_left _ hα)
    have h2 : ∀ α ∈ p₂.eigenVars, α ∉ t.freeIndVars :=
      fun α hα ↦ h α (Finset.mem_union_right _ hα)
    simp only [OneSidedProof.substProof, OneSidedProof.cast_isRegular, OneSidedProof.IsRegular,
      OneSidedProof.cast_eigenVars, OneSidedProof.cast_freeVars, OneSidedProof.substProof_eigenVars,
      Finset.disjoint_union_right] at hd₁ hd₂ ⊢
    exact ⟨ih₁ hr₁ h1, ih₂ hr₂ h2, hd12,
      ⟨disjoint_of_subset_erase_union (p₂.substProof_freeVars_subset t β h2) hd₁.1 h1,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd₁.2 h1⟩,
      ⟨disjoint_of_subset_erase_union (p₁.substProof_freeVars_subset t β h1) hd₂.1 h2,
        disjoint_of_subset_erase_union (Formula.freeIndVars_substInd_subset A t β) hd₂.2 h2⟩⟩
  | exch _ _ p ih => exact ih hreg h

private theorem regularizeAux {Γ : List (Formula L [])} (p : OneSidedProof L Γ) :
    ∀ (next : ℕ), (∀ α ∈ p.freeVars, α < next) →
    ∃ (q : OneSidedProof L Γ) (next' : ℕ),
      next ≤ next' ∧ q.IsRegular ∧
      (∀ α ∈ q.eigenVars, next ≤ α ∧ α < next') ∧
      q.freeVars ⊆ p.freeVars := by
  induction p with
  | lem A =>
    intro next _
    exact ⟨.lem A, next, le_rfl, trivial, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      Finset.Subset.refl _⟩
  | or₁ A B p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    refine ⟨.or₁ A B q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by rcases Finset.mem_union.mp h with h | h <;>
        simp [OneSidedProof.freeVars, h]))⟩, heig, ?_⟩
    exact Finset.union_subset_union_left (Finset.union_subset_union_left hfv)
  | or₂ A B p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    refine ⟨.or₂ A B q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by rcases Finset.mem_union.mp h with h | h <;>
        simp [OneSidedProof.freeVars, h]))⟩, heig, ?_⟩
    exact Finset.union_subset_union_left (Finset.union_subset_union_left hfv)
  | notOr A B p₁ p₂ ih₁ ih₂ =>
    intro next hnext
    obtain ⟨q₁, n₁, hle₁, hreg₁, heig₁, hfv₁⟩ := ih₁ next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    obtain ⟨q₂, n₂, hle₂, hreg₂, heig₂, hfv₂⟩ := ih₂ n₁ (fun α hα ↦
      lt_of_lt_of_le (hnext α (by simp [OneSidedProof.freeVars, hα])) hle₁)
    refine ⟨.notOr A B q₁ q₂, n₂, hle₁.trans hle₂, ⟨hreg₁, hreg₂,
      (disjoint_of_ge_lt (fun α h ↦ (heig₂ α h).1) (fun α h ↦ (heig₁ α h).2)).symm,
      disjoint_of_ge_lt (fun α h ↦ (heig₁ α h).1) (fun α h ↦ by
        simp only [Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact hnext α (by simp [OneSidedProof.freeVars, hfv₂ h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h])),
      disjoint_of_ge_lt (fun α h ↦ hle₁.trans (heig₂ α h).1) (fun α h ↦ by
        simp only [Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact hnext α (by simp [OneSidedProof.freeVars, hfv₁ h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h]))⟩, ?_, ?_⟩
    · intro α hα
      rcases Finset.mem_union.mp hα with h1 | h2
      · exact ⟨(heig₁ α h1).1, lt_of_lt_of_le (heig₁ α h1).2 hle₂⟩
      · exact ⟨hle₁.trans (heig₂ α h2).1, (heig₂ α h2).2⟩
    · exact Finset.union_subset_union_left
        (Finset.union_subset_union_left (Finset.union_subset_union hfv₁ hfv₂))
  | ex A t p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    refine ⟨.ex A t q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by rcases Finset.mem_union.mp h with h | h <;>
        simp [OneSidedProof.freeVars, h]))⟩, heig, ?_⟩
    exact Finset.union_subset_union_left (Finset.union_subset_union_left hfv)
  | @notEx Γ A α hΓ hA p ih =>
    intro next hnext
    let start := max next (α + 1)
    have hstart : ∀ γ ∈ p.freeVars, γ < start := by
      intro γ hγ
      by_cases hγα : γ = α
      · subst hγα; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
      · exact lt_of_lt_of_le (hnext γ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hγα, hγ⟩))) (le_max_left _ _)
    obtain ⟨q₀, n₁, hle, hreg₀, heig₀, hfv₀⟩ := ih start hstart
    have hn₁_eig : ∀ γ ∈ q₀.eigenVars, γ ∉ (Term.fvar (L := L) (Γ := []) n₁).freeIndVars := by
      intro γ hγ hmem
      simp only [Term.freeIndVars, Finset.mem_singleton] at hmem
      have := (heig₀ γ hγ).2; omega
    let q₁ := q₀.substProof (.fvar n₁) α hn₁_eig
    have hseq : (Γ ++ [(A.subst0 (.fvar α)).not]).map (fun B ↦ B.substInd (.fvar n₁) α) =
        Γ ++ [(A.subst0 (.fvar n₁)).not] := by
      rw [List.map_append, List.map_singleton,
        list_map_eq_self (fun B hB ↦ Formula.substInd_not_mem B (.fvar n₁) α (hΓ B hB))]
      simp [Formula.substInd_subst0_fvar A (.fvar n₁) α hA]
    have hle_next : next ≤ n₁ := (le_max_left next (α + 1)).trans hle
    have hΓ' : ∀ B ∈ Γ, n₁ ∉ B.freeIndVars := by
      intro B hB hnB
      have := hnext n₁ ((OneSidedProof.notEx A α hΓ hA p).seqFreeVars_subset_freeVars
        (mem_seqFreeVars.mpr ⟨B, List.mem_append_left _ hB, hnB⟩))
      omega
    have hA' : n₁ ∉ A.ex.freeIndVars := by
      intro hnA; have := hnext n₁ (Finset.mem_union_right _ hnA); omega
    refine ⟨.notEx A n₁ hΓ' hA' (q₁.cast hseq), n₁ + 1, hle_next.trans (Nat.le_succ n₁),
      ⟨by simpa [q₁] using q₀.substProof_isRegular hreg₀ (.fvar n₁) α hn₁_eig,
       fun hn ↦ by
         simp only [OneSidedProof.cast_eigenVars, q₁, OneSidedProof.substProof_eigenVars] at hn
         have := (heig₀ n₁ hn).2; omega,
       disjoint_of_ge_lt
         (fun γ hγ ↦ by
           simp only [OneSidedProof.cast_eigenVars, q₁, OneSidedProof.substProof_eigenVars] at hγ
           exact (le_max_left next (α + 1)).trans (heig₀ γ hγ).1)
         (fun γ hγ ↦ hnext γ (Finset.mem_union_right _ hγ))⟩, ?_, ?_⟩
    · intro γ hγ
      simp only [OneSidedProof.eigenVars, Finset.mem_insert, OneSidedProof.cast_eigenVars, q₁,
        OneSidedProof.substProof_eigenVars] at hγ
      rcases hγ with rfl | hγ
      · exact ⟨hle_next, Nat.lt_succ_self _⟩
      · exact ⟨(le_max_left next (α + 1)).trans (heig₀ γ hγ).1,
          lt_of_lt_of_le (heig₀ γ hγ).2 (Nat.le_succ n₁)⟩
    · intro γ hγ
      simp only [OneSidedProof.freeVars, Finset.mem_union, Finset.mem_erase,
        OneSidedProof.cast_freeVars] at hγ ⊢
      rcases hγ with ⟨hne, hq₁⟩ | hγA
      · rcases Finset.mem_union.mp
            (q₀.substProof_freeVars_subset (.fvar n₁) α hn₁_eig hq₁) with h1 | h2
        · rw [Finset.mem_erase] at h1; exact Or.inl ⟨h1.1, hfv₀ h1.2⟩
        · simp only [Term.freeIndVars, Finset.mem_singleton] at h2
          exact False.elim (hne h2)
      · exact Or.inr hγA
  | contr A p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    exact ⟨.contr A q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by simp [OneSidedProof.freeVars, h]))⟩, heig,
      Finset.union_subset_union_left hfv⟩
  | weak A p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    exact ⟨.weak A q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by simp [OneSidedProof.freeVars, h]))⟩, heig,
      Finset.union_subset_union_left hfv⟩
  | notNot A p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    exact ⟨.notNot A q, n', hle, ⟨hreg, disjoint_of_ge_lt (fun α h ↦ (heig α h).1)
      (fun α h ↦ hnext α (by simp [OneSidedProof.freeVars, h]))⟩, heig,
      Finset.union_subset_union_left hfv⟩
  | cut A p₁ p₂ ih₁ ih₂ =>
    intro next hnext
    obtain ⟨q₁, n₁, hle₁, hreg₁, heig₁, hfv₁⟩ := ih₁ next (fun α hα ↦
      hnext α (by simp [OneSidedProof.freeVars, hα]))
    obtain ⟨q₂, n₂, hle₂, hreg₂, heig₂, hfv₂⟩ := ih₂ n₁ (fun α hα ↦
      lt_of_lt_of_le (hnext α (by simp [OneSidedProof.freeVars, hα])) hle₁)
    refine ⟨.cut A q₁ q₂, n₂, hle₁.trans hle₂, ⟨hreg₁, hreg₂,
      (disjoint_of_ge_lt (fun α h ↦ (heig₂ α h).1) (fun α h ↦ (heig₁ α h).2)).symm,
      disjoint_of_ge_lt (fun α h ↦ (heig₁ α h).1) (fun α h ↦ by
        rcases Finset.mem_union.mp h with h | h
        · exact hnext α (by simp [OneSidedProof.freeVars, hfv₂ h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h])),
      disjoint_of_ge_lt (fun α h ↦ hle₁.trans (heig₂ α h).1) (fun α h ↦ by
        rcases Finset.mem_union.mp h with h | h
        · exact hnext α (by simp [OneSidedProof.freeVars, hfv₁ h])
        · exact hnext α (by simp [OneSidedProof.freeVars, h]))⟩, ?_, ?_⟩
    · intro α hα
      rcases Finset.mem_union.mp hα with h1 | h2
      · exact ⟨(heig₁ α h1).1, lt_of_lt_of_le (heig₁ α h1).2 hle₂⟩
      · exact ⟨hle₁.trans (heig₂ α h2).1, (heig₂ α h2).2⟩
    · exact Finset.union_subset_union_left (Finset.union_subset_union hfv₁ hfv₂)
  | exch σ hσ p ih =>
    intro next hnext
    obtain ⟨q, n', hle, hreg, heig, hfv⟩ := ih next hnext
    exact ⟨.exch σ hσ q, n', hle, hreg, heig, hfv⟩

/-- Every one-sided proof admits an equivalent regular proof of the exact same sequent
(`main.tex:860`, "without loss of generality that all proofs are regular"). -/
theorem OneSidedProof.regularize {Γ : List (Formula L [])} (p : OneSidedProof L Γ) :
    ∃ q : OneSidedProof L Γ, q.IsRegular ∧ q.freeVars ⊆ p.freeVars := by
  let next := if h : p.freeVars.Nonempty then p.freeVars.max' h + 1 else 0
  have hnext : ∀ α ∈ p.freeVars, α < next := by
    intro α hα
    have hne : p.freeVars.Nonempty := ⟨α, hα⟩
    simp only [next, hne, ↓reduceDIte]
    exact Nat.lt_succ_of_le (Finset.le_max' p.freeVars α hα)
  obtain ⟨q, _, _, hreg, _, hfv⟩ := regularizeAux p next hnext
  exact ⟨q, hreg, hfv⟩

/-- Eliminate all unused free individual variables from a proof of a closed sequent by substituting
a closed constant `c : L.Constants`, preserving regularity. -/
theorem OneSidedProof.closeFreeVars (c : L.Constants) {Γ : List (Formula L [])}
    (hclosed : seqFreeVars Γ = ∅) (p : OneSidedProof L Γ) :
    ∃ q : OneSidedProof L Γ, q.IsRegular ∧ q.freeVars = ∅ := by
  obtain ⟨q₀, hreg₀, _⟩ := p.regularize
  have hstep : ∀ (vs : List ℕ) (q : OneSidedProof L Γ),
      q.IsRegular →
      ∃ q' : OneSidedProof L Γ, q'.IsRegular ∧ q'.freeVars ⊆ q.freeVars \ vs.toFinset := by
    intro vs
    induction vs with
    | nil =>
      intro q hq
      exact ⟨q, hq, by simp⟩
    | cons β vs ih =>
      intro q hq
      have hconst : ∀ α ∈ q.eigenVars, α ∉ (Term.const (L := L) (Γ := []) c).freeIndVars := by
        intro α _ hmem
        simp at hmem
      have hseq : Γ.map (fun A ↦ A.substInd (.const c) β) = Γ := by
        refine list_map_eq_self (fun A hA ↦ Formula.substInd_not_mem A (.const c) β ?_)
        intro hβ
        have : β ∈ seqFreeVars Γ := mem_seqFreeVars.mpr ⟨A, hA, hβ⟩
        simp [hclosed] at this
      let q₁ : OneSidedProof L Γ := (q.substProof (.const c) β hconst).cast hseq
      have hreg₁ : q₁.IsRegular := by
        simpa [q₁] using q.substProof_isRegular hq (.const c) β hconst
      obtain ⟨q₂, hreg₂, hfv₂⟩ := ih q₁ hreg₁
      refine ⟨q₂, hreg₂, ?_⟩
      intro x hx
      have hmem := hfv₂ hx
      rw [Finset.mem_sdiff] at hmem ⊢
      have hsub := q.substProof_freeVars_subset (.const c) β hconst
        (by simpa [q₁] using hmem.1)
      have hconst_fv : (Term.const (L := L) (Γ := []) c).freeIndVars = ∅ :=
        Term.freeIndVars_const c
      rw [hconst_fv, Finset.union_empty, Finset.mem_erase] at hsub
      refine ⟨hsub.2, ?_⟩
      simp only [List.toFinset_cons, Finset.mem_insert, not_or]
      exact ⟨hsub.1, hmem.2⟩
  obtain ⟨q, hreg, hfv⟩ := hstep q₀.freeVars.toList q₀ hreg₀
  refine ⟨q, hreg, Finset.eq_empty_iff_forall_notMem.mpr (fun x hx ↦ ?_)⟩
  have h1 := hfv hx
  rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList] at h1
  exact h1.2 h1.1

/-! ### Semantic API Lemmas -/

/-- Free individual variables of the empty sequent. -/
@[simp]
theorem seqFreeVars_nil : seqFreeVars (L := L) [] = ∅ := rfl

/-- Free individual variables of a cons sequent. -/
@[simp]
theorem seqFreeVars_cons (A : Formula L []) (Γ : List (Formula L [])) :
    seqFreeVars (A :: Γ) = A.freeIndVars ∪ seqFreeVars Γ := rfl

/-- Free individual variables of a singleton sequent. -/
theorem seqFreeVars_singleton (A : Formula L []) :
    seqFreeVars [A] = A.freeIndVars := by
  simp [seqFreeVars]

/-- Size of a `lem` proof node. -/
@[simp]
theorem OneSidedProof.size_lem (A : Formula L []) :
    (OneSidedProof.lem A).size = 1 := rfl

/-- Size of an `or₁` proof node. -/
@[simp]
theorem OneSidedProof.size_or₁ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.or₁ A B p).size = p.size + 1 := rfl

/-- Size of an `or₂` proof node. -/
@[simp]
theorem OneSidedProof.size_or₂ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [B])) :
    (OneSidedProof.or₂ A B p).size = p.size + 1 := rfl

/-- Size of a `notOr` proof node. -/
@[simp]
theorem OneSidedProof.size_notOr {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A.not])) (p₂ : OneSidedProof L (Δ ++ [B.not])) :
    (OneSidedProof.notOr A B p₁ p₂).size = p₁.size + p₂.size + 1 := rfl

/-- Size of an `ex` proof node. -/
@[simp]
theorem OneSidedProof.size_ex {Γ : List (Formula L [])} (A : Formula L [.iota])
    (t : Term L [] .iota) (p : OneSidedProof L (Γ ++ [A.subst0 t])) :
    (OneSidedProof.ex A t p).size = p.size + 1 := rfl

/-- Size of a `notEx` proof node. -/
@[simp]
theorem OneSidedProof.size_notEx {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not])) :
    (OneSidedProof.notEx A α hΓ hA p).size = p.size + 1 := rfl

/-- Size of a `contr` proof node. -/
@[simp]
theorem OneSidedProof.size_contr {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A, A])) :
    (OneSidedProof.contr A p).size = p.size + 1 := rfl

/-- Size of a `weak` proof node. -/
@[simp]
theorem OneSidedProof.size_weak {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.weak A p).size = p.size + 1 := rfl

/-- Size of a `notNot` proof node. -/
@[simp]
theorem OneSidedProof.size_notNot {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.notNot A p).size = p.size + 1 := rfl

/-- Size of a `cut` proof node. -/
@[simp]
theorem OneSidedProof.size_cut {Γ Δ : List (Formula L [])} (A : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A])) (p₂ : OneSidedProof L (Δ ++ [A.not])) :
    (OneSidedProof.cut A p₁ p₂).size = p₁.size + p₂.size + 1 := rfl

/-- Size of an `exch` proof node. -/
@[simp]
theorem OneSidedProof.size_exch {Γ Δ : List (Formula L [])}
    (σ : Fin Γ.length ≃ Fin Δ.length) (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.exch σ hσ p).size = p.size + 1 := rfl

/-- Eigenvariables of a `lem` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_lem (A : Formula L []) :
    (OneSidedProof.lem A).eigenVars = ∅ := rfl

/-- Eigenvariables of an `or₁` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_or₁ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.or₁ A B p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of an `or₂` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_or₂ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [B])) :
    (OneSidedProof.or₂ A B p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of a `notOr` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_notOr {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A.not])) (p₂ : OneSidedProof L (Δ ++ [B.not])) :
    (OneSidedProof.notOr A B p₁ p₂).eigenVars = p₁.eigenVars ∪ p₂.eigenVars := rfl

/-- Eigenvariables of an `ex` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_ex {Γ : List (Formula L [])} (A : Formula L [.iota])
    (t : Term L [] .iota) (p : OneSidedProof L (Γ ++ [A.subst0 t])) :
    (OneSidedProof.ex A t p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of a `notEx` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_notEx {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not])) :
    (OneSidedProof.notEx A α hΓ hA p).eigenVars = insert α p.eigenVars := rfl

/-- Eigenvariables of a `contr` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_contr {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A, A])) :
    (OneSidedProof.contr A p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of a `weak` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_weak {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.weak A p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of a `notNot` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_notNot {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.notNot A p).eigenVars = p.eigenVars := rfl

/-- Eigenvariables of a `cut` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_cut {Γ Δ : List (Formula L [])} (A : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A])) (p₂ : OneSidedProof L (Δ ++ [A.not])) :
    (OneSidedProof.cut A p₁ p₂).eigenVars = p₁.eigenVars ∪ p₂.eigenVars := rfl

/-- Eigenvariables of an `exch` proof node. -/
@[simp]
theorem OneSidedProof.eigenVars_exch {Γ Δ : List (Formula L [])}
    (σ : Fin Γ.length ≃ Fin Δ.length) (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.exch σ hσ p).eigenVars = p.eigenVars := rfl

/-- Any proof with no eigenvariables is regular. -/
theorem OneSidedProof.isRegular_of_eigenVars_eq_empty {Γ : List (Formula L [])}
    {p : OneSidedProof L Γ} (h : p.eigenVars = ∅) : p.IsRegular := by
  induction p with
  | lem _ => trivial
  | or₁ _ _ _ ih =>
    rw [OneSidedProof.eigenVars_or₁] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | or₂ _ _ _ ih =>
    rw [OneSidedProof.eigenVars_or₂] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | notOr _ _ _ _ ih₁ ih₂ =>
    rw [OneSidedProof.eigenVars_notOr, Finset.union_eq_empty] at h
    exact ⟨ih₁ h.1, ih₂ h.2, by rw [h.1]; exact Finset.disjoint_empty_left _,
      by rw [h.1]; exact Finset.disjoint_empty_left _,
      by rw [h.2]; exact Finset.disjoint_empty_left _⟩
  | ex _ _ _ ih =>
    rw [OneSidedProof.eigenVars_ex] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | notEx _ α _ _ _ _ => exact absurd h (Finset.insert_ne_empty α _)
  | contr _ _ ih =>
    rw [OneSidedProof.eigenVars_contr] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | weak _ _ ih =>
    rw [OneSidedProof.eigenVars_weak] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | notNot _ _ ih =>
    rw [OneSidedProof.eigenVars_notNot] at h
    exact ⟨ih h, by rw [h]; exact Finset.disjoint_empty_left _⟩
  | cut _ _ _ ih₁ ih₂ =>
    rw [OneSidedProof.eigenVars_cut, Finset.union_eq_empty] at h
    exact ⟨ih₁ h.1, ih₂ h.2, by rw [h.1]; exact Finset.disjoint_empty_left _,
      by rw [h.1]; exact Finset.disjoint_empty_left _,
      by rw [h.2]; exact Finset.disjoint_empty_left _⟩
  | exch _ _ _ ih => exact ih h

/-- Free individual variables of a `lem` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_lem (A : Formula L []) :
    (OneSidedProof.lem A).freeVars = A.freeIndVars := rfl

/-- Free individual variables of an `or₁` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_or₁ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.or₁ A B p).freeVars = p.freeVars ∪ A.freeIndVars ∪ B.freeIndVars := rfl

/-- Free individual variables of an `or₂` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_or₂ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [B])) :
    (OneSidedProof.or₂ A B p).freeVars = p.freeVars ∪ A.freeIndVars ∪ B.freeIndVars := rfl

/-- Free individual variables of a `notOr` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_notOr {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A.not])) (p₂ : OneSidedProof L (Δ ++ [B.not])) :
    (OneSidedProof.notOr A B p₁ p₂).freeVars =
      p₁.freeVars ∪ p₂.freeVars ∪ A.freeIndVars ∪ B.freeIndVars := rfl

/-- Free individual variables of an `ex` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_ex {Γ : List (Formula L [])} (A : Formula L [.iota])
    (t : Term L [] .iota) (p : OneSidedProof L (Γ ++ [A.subst0 t])) :
    (OneSidedProof.ex A t p).freeVars = p.freeVars ∪ A.freeIndVars ∪ t.freeIndVars := rfl

/-- Free individual variables of a `notEx` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_notEx {Γ : List (Formula L [])} (A : Formula L [.iota]) (α : ℕ)
    (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not])) :
    (OneSidedProof.notEx A α hΓ hA p).freeVars = p.freeVars.erase α ∪ A.freeIndVars := rfl

/-- Free individual variables of a `contr` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_contr {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A, A])) :
    (OneSidedProof.contr A p).freeVars = p.freeVars ∪ A.freeIndVars := rfl

/-- Free individual variables of a `weak` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_weak {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.weak A p).freeVars = p.freeVars ∪ A.freeIndVars := rfl

/-- Free individual variables of a `notNot` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_notNot {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) :
    (OneSidedProof.notNot A p).freeVars = p.freeVars ∪ A.freeIndVars := rfl

/-- Free individual variables of a `cut` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_cut {Γ Δ : List (Formula L [])} (A : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A])) (p₂ : OneSidedProof L (Δ ++ [A.not])) :
    (OneSidedProof.cut A p₁ p₂).freeVars = p₁.freeVars ∪ p₂.freeVars ∪ A.freeIndVars := rfl

/-- Free individual variables of an `exch` proof node. -/
@[simp]
theorem OneSidedProof.freeVars_exch {Γ Δ : List (Formula L [])}
    (σ : Fin Γ.length ≃ Fin Δ.length) (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i])
    (p : OneSidedProof L Γ) :
    (OneSidedProof.exch σ hσ p).freeVars = p.freeVars := rfl

/-- Proof substitution on a `lem` axiom node. -/
theorem OneSidedProof.substProof_lem (A : Formula L []) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.lem A).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.lem A).substProof t β h = .lem (A.substInd t β) := rfl

/-- Proof substitution on a `weak` node. -/
theorem OneSidedProof.substProof_weak {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L Γ) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.weak A p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.weak A p).substProof t β h =
      ((OneSidedProof.weak (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) (p.substProof t β h)).cast (by simp)) := rfl

/-- Proof substitution on an `or₁` node. -/
theorem OneSidedProof.substProof_or₁ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.or₁ A B p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.or₁ A B p).substProof t β h =
      ((OneSidedProof.or₁ (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) (B.substInd t β)
        ((p.substProof t β h).cast (by simp))).cast (by simp)) := rfl

/-- Proof substitution on an `or₂` node. -/
theorem OneSidedProof.substProof_or₂ {Γ : List (Formula L [])} (A B : Formula L [])
    (p : OneSidedProof L (Γ ++ [B])) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.or₂ A B p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.or₂ A B p).substProof t β h =
      ((OneSidedProof.or₂ (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) (B.substInd t β)
        ((p.substProof t β h).cast (by simp))).cast (by simp)) := rfl

/-- Proof substitution on a `notOr` node. -/
theorem OneSidedProof.substProof_notOr {Γ Δ : List (Formula L [])} (A B : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A.not])) (p₂ : OneSidedProof L (Δ ++ [B.not]))
    (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.notOr A B p₁ p₂).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.notOr A B p₁ p₂).substProof t β h =
      ((OneSidedProof.notOr
        (Γ := Γ.map (fun C ↦ C.substInd t β)) (Δ := Δ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) (B.substInd t β)
        ((p₁.substProof t β (fun α hα ↦ h α (Finset.mem_union_left _ hα))).cast (by simp))
        ((p₂.substProof t β (fun α hα ↦ h α (Finset.mem_union_right _ hα))).cast (by simp))).cast
        (by simp [List.map_append])) := rfl

/-- Proof substitution on an `ex` node. -/
theorem OneSidedProof.substProof_ex {Γ : List (Formula L [])} (A : Formula L [.iota])
    (s : Term L [] .iota) (p : OneSidedProof L (Γ ++ [A.subst0 s]))
    (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.ex A s p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.ex A s p).substProof t β h =
      ((OneSidedProof.ex (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t.weaken β) (s.substInd t β)
        ((p.substProof t β h).cast (by simp [Formula.substInd_subst0]))).cast (by simp)) := rfl

/-- Proof substitution on a `notEx` node when the substituted variable equals the eigenvariable. -/
theorem OneSidedProof.substProof_notEx_eq {Γ : List (Formula L [])} (A : Formula L [.iota])
    (α : ℕ) (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not]))
    (t : Term L [] .iota)
    (h : ∀ γ ∈ (OneSidedProof.notEx A α hΓ hA p).eigenVars, γ ∉ t.freeIndVars)
    (heq : Γ ++ [A.ex.not] = (Γ ++ [A.ex.not]).map (fun B ↦ B.substInd t α)) :
    (OneSidedProof.notEx A α hΓ hA p).substProof t α h =
      (OneSidedProof.notEx A α hΓ hA p).cast heq := by
  simp [OneSidedProof.substProof]

/-- Proof substitution on a `notEx` node when the substituted variable differs from the
eigenvariable. -/
theorem OneSidedProof.substProof_notEx_ne {Γ : List (Formula L [])} (A : Formula L [.iota])
    (α : ℕ) (hΓ : ∀ B ∈ Γ, α ∉ B.freeIndVars) (hA : α ∉ A.ex.freeIndVars)
    (p : OneSidedProof L (Γ ++ [(A.subst0 (.fvar α)).not]))
    (t : Term L [] .iota) (β : ℕ) (hne : α ≠ β)
    (h : ∀ γ ∈ (OneSidedProof.notEx A α hΓ hA p).eigenVars, γ ∉ t.freeIndVars)
    (hΓ' : ∀ B ∈ Γ.map (fun C ↦ C.substInd t β), α ∉ B.freeIndVars)
    (hA' : α ∉ (A.substInd t.weaken β).ex.freeIndVars)
    (hsub : (Γ ++ [(A.subst0 (.fvar α)).not]).map (fun C ↦ C.substInd t β) =
      Γ.map (fun C ↦ C.substInd t β) ++ [((A.substInd t.weaken β).subst0 (.fvar α)).not])
    (hseq : Γ.map (fun C ↦ C.substInd t β) ++ [(A.substInd t.weaken β).ex.not] =
      (Γ ++ [A.ex.not]).map (fun C ↦ C.substInd t β)) :
    (OneSidedProof.notEx A α hΓ hA p).substProof t β h =
      ((OneSidedProof.notEx (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t.weaken β) α hΓ' hA'
        ((p.substProof t β (fun γ hγ ↦ h γ (Finset.mem_insert_of_mem hγ))).cast hsub)).cast
        hseq) := by
  simp [OneSidedProof.substProof, hne]

/-- Proof substitution on a `contr` node. -/
theorem OneSidedProof.substProof_contr {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A, A])) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.contr A p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.contr A p).substProof t β h =
      ((OneSidedProof.contr (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) ((p.substProof t β h).cast (by simp))).cast (by simp)) := rfl

/-- Proof substitution on a `notNot` node. -/
theorem OneSidedProof.substProof_notNot {Γ : List (Formula L [])} (A : Formula L [])
    (p : OneSidedProof L (Γ ++ [A])) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.notNot A p).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.notNot A p).substProof t β h =
      ((OneSidedProof.notNot (Γ := Γ.map (fun C ↦ C.substInd t β))
        (A.substInd t β) ((p.substProof t β h).cast (by simp))).cast (by simp)) := rfl

/-- Proof substitution on a `cut` node. -/
theorem OneSidedProof.substProof_cut {Γ Δ : List (Formula L [])} (A : Formula L [])
    (p₁ : OneSidedProof L (Γ ++ [A])) (p₂ : OneSidedProof L (Δ ++ [A.not]))
    (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.cut A p₁ p₂).eigenVars, α ∉ t.freeIndVars) :
    (OneSidedProof.cut A p₁ p₂).substProof t β h =
      ((OneSidedProof.cut
        (Γ := Γ.map (fun C ↦ C.substInd t β)) (Δ := Δ.map (fun C ↦ C.substInd t β))
        (A.substInd t β)
        ((p₁.substProof t β (fun α hα ↦ h α (Finset.mem_union_left _ hα))).cast (by simp))
        ((p₂.substProof t β (fun α hα ↦ h α (Finset.mem_union_right _ hα))).cast (by simp))).cast
        (by simp [List.map_append])) := rfl

/-- Proof substitution on an `exch` node. -/
theorem OneSidedProof.substProof_exch {Γ Δ : List (Formula L [])}
    (σ : Fin Γ.length ≃ Fin Δ.length) (hσ : ∀ i : Fin Γ.length, Δ[σ i] = Γ[i])
    (p : OneSidedProof L Γ) (t : Term L [] .iota) (β : ℕ)
    (h : ∀ α ∈ (OneSidedProof.exch σ hσ p).eigenVars, α ∉ t.freeIndVars)
    (hσ' : ∀ i : Fin (Γ.map (fun A ↦ A.substInd t β)).length,
      (Δ.map (fun A ↦ A.substInd t β))[(((finCongr (List.length_map _)).trans σ).trans
        (finCongr (List.length_map _).symm)) i] = (Γ.map (fun A ↦ A.substInd t β))[i]) :
    (OneSidedProof.exch σ hσ p).substProof t β h =
      .exch (((finCongr (List.length_map _)).trans σ).trans
        (finCongr (List.length_map _).symm)) hσ' (p.substProof t β h) := rfl

end Papers.arxiv_2603_14933
