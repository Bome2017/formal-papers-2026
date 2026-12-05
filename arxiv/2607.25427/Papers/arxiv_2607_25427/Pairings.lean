module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Set Pairings and Bath-Correlation Factors for NMQSD

Formalization of the combinatorial pairing set `𝒫_{2m}`, its recursive cardinality identity
`|𝒫_{2m}| = (2m - 1)‼`, and the associated bath-correlation and operator factors from Section 2.1
and Appendix A of Zhenning Cai and Quanhui Zhu, *A General First- and Second-Order Numerical Solver
for Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`).

## Main declarations

* `Papers.arxiv_2607_25427.Pairing`, `Papers.arxiv_2607_25427.pairSplitEquiv`,
  `Papers.arxiv_2607_25427.pairingSuccEquiv`.
* `Papers.arxiv_2607_25427.card_pairing_eq_doubleFactorial`,
  `Papers.arxiv_2607_25427.card_pairing_div_factorial`,
  `Papers.arxiv_2607_25427.card_pairing_lower_indices`.
* `Papers.arxiv_2607_25427.pairingBathFactor`, `Papers.arxiv_2607_25427.pairingBathFactor_def`,
  `Papers.arxiv_2607_25427.pairingBathFactor_zero`,
  `Papers.arxiv_2607_25427.pairingBathFactor_congr`,
  `Papers.arxiv_2607_25427.norm_pairingBathFactor_le`,
  `Papers.arxiv_2607_25427.pairingBathFactor_succ`.
* `Papers.arxiv_2607_25427.pairingOpList`, `Papers.arxiv_2607_25427.pairingOpList_def`,
  `Papers.arxiv_2607_25427.pairingOpList_zero`,
  `Papers.arxiv_2607_25427.mem_pairingOpList`,
  `Papers.arxiv_2607_25427.pairingOpList_map_fst`,
  `Papers.arxiv_2607_25427.norm_pairingOpList_prod_le`,
  `Papers.arxiv_2607_25427.pairingOpList_pairwise_ge_of_strictMono`,
  `Papers.arxiv_2607_25427.pairingOpList_succ_perm`.

## Source correspondence

* Section 2.1: Definition of `𝒫_{2m}` and `ℒ_P(s_1, …, s_{2m})`.
* Appendix A: Recursive pairing decomposition for `s_{2m} = t`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace Papers.arxiv_2607_25427

/-- A pairing `P ∈ 𝒫_{2m}` on `Fin (2 * m)`, as a fixed-point-free involution. -/
abbrev Pairing (m : ℕ) : Type :=
  ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution (Fin (2 * m))

/-- Equivalence splitting `Fin (2 * m + 2)` into `{l.castSucc, Fin.last (2 * m + 1)}` and the
remaining `2 * m` indices via `l.succAbove`. -/
def pairSplitEquiv {m : ℕ} (l : Fin (2 * m + 1)) :
    Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * m + 2) where
  toFun
    | Sum.inl 0 => l.castSucc
    | Sum.inl 1 => Fin.last (2 * m + 1)
    | Sum.inr j => (l.succAbove j).castSucc
  invFun x :=
    Fin.lastCases (Sum.inl 1)
      (fun y ↦ l.succAboveCases (Sum.inl 0) (fun j ↦ Sum.inr j) y) x
  left_inv x := by
    rcases x with a | j
    · fin_cases a <;> simp
    · simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun y ↦ ?_) x
    · simp
    · simp only [Fin.lastCases_castSucc]
      refine l.succAboveCases ?_ (fun j ↦ ?_) y <;> simp

@[simp]
theorem pairSplitEquiv_inl_zero {m : ℕ} (l : Fin (2 * m + 1)) :
    pairSplitEquiv l (Sum.inl 0) = l.castSucc := rfl

@[simp]
theorem pairSplitEquiv_inl_one {m : ℕ} (l : Fin (2 * m + 1)) :
    pairSplitEquiv l (Sum.inl 1) = Fin.last (2 * m + 1) := rfl

@[simp]
theorem pairSplitEquiv_inr {m : ℕ} (l : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    pairSplitEquiv l (Sum.inr j) = (l.succAbove j).castSucc := rfl

@[simp]
theorem pairSplitEquiv_symm_castSucc_self {m : ℕ} (l : Fin (2 * m + 1)) :
    (pairSplitEquiv l).symm l.castSucc = Sum.inl 0 := by
  rw [← pairSplitEquiv_inl_zero l, Equiv.symm_apply_apply]

@[simp]
theorem pairSplitEquiv_symm_last {m : ℕ} (l : Fin (2 * m + 1)) :
    (pairSplitEquiv l).symm (Fin.last (2 * m + 1)) = Sum.inl 1 := by
  rw [← pairSplitEquiv_inl_one l, Equiv.symm_apply_apply]

@[simp]
theorem pairSplitEquiv_symm_succAbove {m : ℕ} (l : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    (pairSplitEquiv l).symm (l.succAbove j).castSucc = Sum.inr j := by
  rw [← pairSplitEquiv_inr l, Equiv.symm_apply_apply]

private def pairingSuccQFun (m : ℕ) (P : Pairing (m + 1)) (j : Fin (2 * m)) : Fin (2 * m) :=
  let lastIdx : Fin (2 * m + 2) := Fin.last (2 * m + 1)
  let partner := P lastIdx
  let l : Fin (2 * m + 1) :=
    ⟨partner.val, Nat.lt_of_le_of_ne (Fin.is_le partner)
      (Fin.val_ne_of_ne (P.apply_ne_self lastIdx))⟩
  let σ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) :=
    Equiv.permCongr (pairSplitEquiv l).symm P.toEquiv
  match σ (Sum.inr j) with
  | Sum.inr k => k
  | Sum.inl _ => ⟨0, Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)⟩

private def pairingSuccToFun (m : ℕ) (P : Pairing (m + 1)) : Fin (2 * m + 1) × Pairing m :=
  let lastIdx : Fin (2 * m + 2) := Fin.last (2 * m + 1)
  let partner := P lastIdx
  have hpartner_ne : partner ≠ lastIdx := P.apply_ne_self lastIdx
  let l : Fin (2 * m + 1) :=
    ⟨partner.val, Nat.lt_of_le_of_ne (Fin.is_le partner) (Fin.val_ne_of_ne hpartner_ne)⟩
  have hl_eq : l.castSucc = partner := Fin.ext rfl
  let σ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) :=
    Equiv.permCongr (pairSplitEquiv l).symm P.toEquiv
  have hσ_inl1 : σ (Sum.inl 1) = Sum.inl 0 := by
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, pairSplitEquiv_inl_one]
    have hP1 : P.toEquiv (Fin.last (2 * m + 1)) = l.castSucc := hl_eq.symm
    rw [hP1, pairSplitEquiv_symm_castSucc_self]
  have hσ_inl0 : σ (Sum.inl 0) = Sum.inl 1 := by
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, pairSplitEquiv_inl_zero]
    have hP0 : P.toEquiv l.castSucc = Fin.last (2 * m + 1) := by
      rw [hl_eq]; exact P.involutive lastIdx
    rw [hP0, pairSplitEquiv_symm_last]
  have hσ_inv : ∀ x, σ (σ x) = x := by
    intro x
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [P.involutive, Equiv.symm_apply_apply]
  have hσ_inr : ∀ j : Fin (2 * m), ∃ k : Fin (2 * m), σ (Sum.inr j) = Sum.inr k := by
    intro j
    cases h : σ (Sum.inr j) with
    | inr k => exact ⟨k, rfl⟩
    | inl a =>
      fin_cases a
      · exact absurd (σ.injective (h.trans hσ_inl1.symm)) (by simp)
      · exact absurd (σ.injective (h.trans hσ_inl0.symm)) (by simp)
  have hq_spec : ∀ j : Fin (2 * m), σ (Sum.inr j) = Sum.inr (pairingSuccQFun m P j) := by
    intro j
    obtain ⟨k, hk⟩ := hσ_inr j
    change σ (Sum.inr j) = Sum.inr (match σ (Sum.inr j) with | Sum.inr k => k | Sum.inl _ => _)
    rw [hk]
  have hq_inv : Function.Involutive (pairingSuccQFun m P) := by
    intro j
    exact Sum.inr.inj (by rw [← hq_spec, ← hq_spec, hσ_inv])
  have hq_nofix : ∀ j : Fin (2 * m), pairingSuccQFun m P j ≠ j := by
    intro j hjj
    have h1 : σ (Sum.inr j) = Sum.inr j := by rw [hq_spec, hjj]
    have h2 : P (pairSplitEquiv l (Sum.inr j)) = pairSplitEquiv l (Sum.inr j) := by
      have := congrArg (pairSplitEquiv l) h1
      simpa [σ] using this
    exact P.apply_ne_self _ h2
  ⟨l, ProbabilityTheory.ConfigurationModel.FixedPointFreeInvolution.ofFun
    (pairingSuccQFun m P) hq_inv hq_nofix⟩

private lemma pairingSuccToFun_fst (m : ℕ) (P : Pairing (m + 1)) :
    ((pairingSuccToFun m P).1 : Fin (2 * m + 1)).castSucc = P (Fin.last (2 * m + 1)) :=
  Fin.ext rfl

private lemma pairingSuccToFun_snd_apply (m : ℕ) (P : Pairing (m + 1)) (j : Fin (2 * m)) :
    ((pairingSuccToFun m P).1.succAbove ((pairingSuccToFun m P).2 j)).castSucc =
      P ((pairingSuccToFun m P).1.succAbove j).castSucc := by
  change ((pairingSuccToFun m P).1.succAbove (pairingSuccQFun m P j)).castSucc =
    P ((pairingSuccToFun m P).1.succAbove j).castSucc
  set l := (pairingSuccToFun m P).1
  set σ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) :=
    Equiv.permCongr (pairSplitEquiv l).symm P.toEquiv
  have hσ_inl1 : σ (Sum.inl 1) = Sum.inl 0 := by
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, pairSplitEquiv_inl_one]
    have hP1 : P.toEquiv (Fin.last (2 * m + 1)) = l.castSucc := (pairingSuccToFun_fst m P).symm
    rw [hP1, pairSplitEquiv_symm_castSucc_self]
  have hσ_inl0 : σ (Sum.inl 0) = Sum.inl 1 := by
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, pairSplitEquiv_inl_zero]
    have hP0 : P.toEquiv l.castSucc = Fin.last (2 * m + 1) := by
      rw [pairingSuccToFun_fst m P]; exact P.involutive _
    rw [hP0, pairSplitEquiv_symm_last]
  have hq : pairingSuccQFun m P j =
      match σ (Sum.inr j) with
      | Sum.inr k => k
      | Sum.inl _ => ⟨0, Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)⟩ := rfl
  rw [hq]
  cases h : σ (Sum.inr j) with
  | inr k =>
    have h' := congrArg (pairSplitEquiv l) h
    simp only [σ, Equiv.permCongr_apply, Equiv.symm_symm, pairSplitEquiv_inr] at h'
    simpa using h'.symm
  | inl a =>
    fin_cases a
    · exact absurd (σ.injective (h.trans hσ_inl1.symm)) (by simp)
    · exact absurd (σ.injective (h.trans hσ_inl0.symm)) (by simp)

private def pairingSuccInvFun (m : ℕ) (x : Fin (2 * m + 1) × Pairing m) : Pairing (m + 1) :=
  let l := x.1
  let Q := x.2
  let τ : Equiv.Perm (Fin 2 ⊕ Fin (2 * m)) :=
    Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) Q.toEquiv
  let p : Equiv.Perm (Fin (2 * m + 2)) := Equiv.permCongr (pairSplitEquiv l) τ
  have hp_inv : Function.Involutive p := by
    intro i
    obtain ⟨y, rfl⟩ := (pairSplitEquiv l).surjective i
    simp only [p, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    congr 1
    rcases y with a | j
    · fin_cases a <;> simp [τ]
    · simp [τ]
  have hp_nofix : ∀ i : Fin (2 * m + 2), p i ≠ i := by
    intro i hi
    obtain ⟨y, rfl⟩ := (pairSplitEquiv l).surjective i
    simp only [p, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    have hτ : τ y = y := (pairSplitEquiv l).injective hi
    rcases y with a | j
    · fin_cases a <;> simp [τ] at hτ
    · simp only [τ, Equiv.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at hτ
      exact Q.apply_ne_self j hτ
  ⟨p, hp_inv, hp_nofix⟩

@[simp]
private lemma pairingSuccInvFun_last {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m) :
    pairingSuccInvFun m (l, Q) (Fin.last (2 * m + 1)) = l.castSucc := by
  change (pairSplitEquiv l) (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) Q.toEquiv
    ((pairSplitEquiv l).symm (Fin.last (2 * m + 1)))) = l.castSucc
  simp

@[simp]
private lemma pairingSuccInvFun_castSucc_self {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m) :
    pairingSuccInvFun m (l, Q) l.castSucc = Fin.last (2 * m + 1) := by
  change (pairSplitEquiv l) (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) Q.toEquiv
    ((pairSplitEquiv l).symm l.castSucc)) = Fin.last (2 * m + 1)
  simp

@[simp]
private lemma pairingSuccInvFun_succAbove {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m)
    (j : Fin (2 * m)) :
    pairingSuccInvFun m (l, Q) (l.succAbove j).castSucc = (l.succAbove (Q j)).castSucc := by
  change (pairSplitEquiv l) (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) Q.toEquiv
    ((pairSplitEquiv l).symm (l.succAbove j).castSucc)) = (l.succAbove (Q j)).castSucc
  simp

/-- Canonical recursive decomposition `𝒫_{2(m+1)} ≃ Fin (2m + 1) × 𝒫_{2m}`, pairing
`Fin.last (2 * m + 1)` with `l.castSucc` and restricting to the remaining `2 * m` indices. -/
@[no_expose]
def pairingSuccEquiv (m : ℕ) : Pairing (m + 1) ≃ Fin (2 * m + 1) × Pairing m where
  toFun := pairingSuccToFun m
  invFun := pairingSuccInvFun m
  left_inv P := by
    ext i
    refine Fin.val_eq_of_eq ?_
    set l := (pairingSuccToFun m P).1
    have hl : l.castSucc = P (Fin.last (2 * m + 1)) := pairingSuccToFun_fst m P
    obtain ⟨x, rfl⟩ := (pairSplitEquiv l).surjective i
    rcases x with a | j
    · fin_cases a
      · change pairingSuccInvFun m (pairingSuccToFun m P) l.castSucc = P l.castSucc
        rw [pairingSuccInvFun_castSucc_self, hl, P.apply_apply]
      · change pairingSuccInvFun m (pairingSuccToFun m P) (Fin.last (2 * m + 1)) =
          P (Fin.last (2 * m + 1))
        rw [pairingSuccInvFun_last, hl]
    · change pairingSuccInvFun m (pairingSuccToFun m P) (l.succAbove j).castSucc =
        P (l.succAbove j).castSucc
      rw [pairingSuccInvFun_succAbove]
      exact pairingSuccToFun_snd_apply m P j
  right_inv x := by
    rcases x with ⟨l, Q⟩
    have hfst : (pairingSuccToFun m (pairingSuccInvFun m (l, Q))).1 = l := by
      rw [← Fin.castSucc_inj, pairingSuccToFun_fst, pairingSuccInvFun_last]
    refine Prod.ext hfst ?_
    ext j
    refine Fin.val_eq_of_eq ?_
    have hsnd := pairingSuccToFun_snd_apply m (pairingSuccInvFun m (l, Q)) j
    rw [hfst, pairingSuccInvFun_succAbove, Fin.castSucc_inj] at hsnd
    exact l.succAbove_right_injective hsnd

@[simp]
theorem pairingSuccEquiv_symm_last {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m) :
    ((pairingSuccEquiv m).symm (l, Q)) (Fin.last (2 * m + 1)) = l.castSucc :=
  pairingSuccInvFun_last l Q

@[simp]
theorem pairingSuccEquiv_symm_castSucc_self {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m) :
    ((pairingSuccEquiv m).symm (l, Q)) l.castSucc = Fin.last (2 * m + 1) :=
  pairingSuccInvFun_castSucc_self l Q

@[simp]
theorem pairingSuccEquiv_symm_succAbove {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m)
    (j : Fin (2 * m)) :
    ((pairingSuccEquiv m).symm (l, Q)) (l.succAbove j).castSucc = (l.succAbove (Q j)).castSucc :=
  pairingSuccInvFun_succAbove l Q j

open ProbabilityTheory.ConfigurationModel in
/-- The number of pairings `𝒫_{2m}` equals `(2 * m - 1)‼`. -/
theorem card_pairing_eq_doubleFactorial (m : ℕ) :
    Fintype.card (Pairing m) = (2 * m - 1)‼ :=
  (FixedPointFreeInvolution.card_of_card_eq_two_mul m (Fintype.card_fin (2 * m))).trans
    (pairingCount_eq_doubleFactorial m)

open ProbabilityTheory.ConfigurationModel in
/-- Combinatorial identity `|𝒫_{2m}| / (2m)! = (2^m * m!)⁻¹` in `ℝ`. -/
theorem card_pairing_div_factorial (m : ℕ) :
    (Fintype.card (Pairing m) : ℝ) / ((2 * m)! : ℝ) = ((2 : ℝ) ^ m * (m ! : ℝ))⁻¹ := by
  rw [FixedPointFreeInvolution.card_of_card_eq_two_mul m (Fintype.card_fin (2 * m)),
    cast_pairingCount m]
  have h2m : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have hden : (2 : ℝ) ^ m * (m ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- Bath-correlation factor `ℒ_P(s_1, …, s_{2m}) = ∏_{j=1}^m α(s_{P(2j)}, s_{P(2j-1)})`,
indexed over the `m` lower pair endpoints `i < P i`. -/
def pairingBathFactor (α : ℝ → ℝ → ℂ) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i), α (s (P i)) (s i)

/-- Unfolding equation for `pairingBathFactor`. -/
theorem pairingBathFactor_def (α : ℝ → ℝ → ℂ) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ) :
    pairingBathFactor α P s =
      ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i), α (s (P i)) (s i) :=
  rfl

@[simp]
theorem pairingBathFactor_zero (α : ℝ → ℝ → ℂ) (P : Pairing 0) (s : Fin (2 * 0) → ℝ) :
    pairingBathFactor α P s = 1 := by
  simp [pairingBathFactor_def]

theorem pairingBathFactor_congr {m : ℕ} {α₁ α₂ : ℝ → ℝ → ℂ} (P : Pairing m) (s : Fin (2 * m) → ℝ)
    (h : ∀ i : Fin (2 * m), i < P i → α₁ (s (P i)) (s i) = α₂ (s (P i)) (s i)) :
    pairingBathFactor α₁ P s = pairingBathFactor α₂ P s := by
  rw [pairingBathFactor_def, pairingBathFactor_def]
  exact Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_filter.1 hi).2

private def succAboveCastSuccEmb {m : ℕ} (l : Fin (2 * m + 1)) :
    Fin (2 * m) ↪ Fin (2 * (m + 1)) where
  toFun j := (l.succAbove j).castSucc
  inj' _ _ h := l.succAbove_right_injective (Fin.castSucc_inj.1 h)

@[simp]
private lemma succAboveCastSuccEmb_apply {m : ℕ} (l : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    succAboveCastSuccEmb l j = (l.succAbove j).castSucc := rfl

private lemma filter_pairing_succ {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m) :
    Finset.univ.filter (fun i : Fin (2 * (m + 1)) ↦
      i < ((pairingSuccEquiv m).symm (l, Q)) i) =
    insert l.castSucc
      ((Finset.univ.filter (fun j : Fin (2 * m) ↦ j < Q j)).map (succAboveCastSuccEmb l)) := by
  set P := (pairingSuccEquiv m).symm (l, Q)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
    succAboveCastSuccEmb_apply]
  obtain ⟨x, rfl⟩ := (pairSplitEquiv l).surjective i
  rcases x with a | j
  · fin_cases a
    · change pairSplitEquiv l (Sum.inl 0) < P (pairSplitEquiv l (Sum.inl 0)) ↔
        pairSplitEquiv l (Sum.inl 0) = l.castSucc ∨ _
      simp [P]
    · change pairSplitEquiv l (Sum.inl 1) < P (pairSplitEquiv l (Sum.inl 1)) ↔
        pairSplitEquiv l (Sum.inl 1) = l.castSucc ∨ _
      simp [P, not_lt_of_gt (Fin.castSucc_lt_last l), (Fin.castSucc_ne_last l).symm]
  · simp only [pairSplitEquiv_inr, P, pairingSuccEquiv_symm_succAbove, Fin.castSucc_lt_castSucc_iff,
      Fin.succAbove_lt_succAbove_iff, Fin.castSucc_inj]
    constructor
    · intro hj
      exact Or.inr ⟨j, hj, rfl⟩
    · rintro (h | ⟨j', hj', h⟩)
      · exact absurd h (Fin.succAbove_ne l j)
      · rwa [← l.succAbove_right_injective h]

/-- Each pairing `P ∈ 𝒫_{2m}` has exactly `m` lower endpoints `i < P i`. -/
theorem card_pairing_lower_indices {m : ℕ} (P : Pairing m) :
    (Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨⟨l, Q⟩, rfl⟩ := (pairingSuccEquiv m).symm.surjective P
    rw [filter_pairing_succ l Q, Finset.card_insert_of_notMem, Finset.card_map, ih]
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      succAboveCastSuccEmb_apply, Fin.castSucc_inj, not_exists, not_and]
    intro j _ h
    exact Fin.succAbove_ne l j h

/-- Norm bound `‖pairingBathFactor α P s‖ ≤ C ^ m` when `‖α (s (P i)) (s i)‖ ≤ C`. -/
theorem norm_pairingBathFactor_le {m : ℕ} (α : ℝ → ℝ → ℂ) (P : Pairing m)
    (s : Fin (2 * m) → ℝ) {C : ℝ} (hC : ∀ i : Fin (2 * m), i < P i → ‖α (s (P i)) (s i)‖ ≤ C) :
    ‖pairingBathFactor α P s‖ ≤ C ^ m := by
  rw [pairingBathFactor_def, norm_prod]
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i), ‖α (s (P i)) (s i)‖
      ≤ ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i), C := by
        gcongr with i hi
        exact hC i (Finset.mem_filter.1 hi).2
    _ = C ^ m := by rw [Finset.prod_const, card_pairing_lower_indices P]

/-- Recursive factorization of `pairingBathFactor` along `pairingSuccEquiv`. -/
theorem pairingBathFactor_succ {m : ℕ} (α : ℝ → ℝ → ℂ) (l : Fin (2 * m + 1)) (Q : Pairing m)
    (s' : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    pairingBathFactor α ((pairingSuccEquiv m).symm (l, Q)) (Fin.snoc s' t) =
      α t (s' l) * pairingBathFactor α Q (Fin.removeNth l s') := by
  rw [pairingBathFactor_def, filter_pairing_succ l Q, Finset.prod_insert]
  · simp only [pairingSuccEquiv_symm_castSucc_self]
    change α ((Fin.snoc (α := fun _ ↦ ℝ) s' t) (Fin.last (2 * m + 1)))
        ((Fin.snoc (α := fun _ ↦ ℝ) s' t) l.castSucc) * _ = _
    rw [Fin.snoc_last, Fin.snoc_castSucc]
    congr 1
    rw [Finset.prod_map, pairingBathFactor_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [succAboveCastSuccEmb_apply, pairingSuccEquiv_symm_succAbove]
    change α ((Fin.snoc (α := fun _ ↦ ℝ) s' t) (l.succAbove (Q j)).castSucc)
        ((Fin.snoc (α := fun _ ↦ ℝ) s' t) (l.succAbove j).castSucc) = _
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      succAboveCastSuccEmb_apply, Fin.castSucc_inj, not_exists, not_and]
    intro j _ h
    exact Fin.succAbove_ne l j h

/-- Time-tagged operator factor `[L†(s_{P(2j)}), L(s_{P(2j-1)})]` associated with a pairing `P`,
ordered in descending index order so that monotone time tuples are already sorted. -/
def pairingOpList {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ) :
    List (ℝ × (H →L[ℂ] H)) :=
  (List.finRange (2 * m)).reverse.map fun i ↦
    (s i, if i < P i then L (s i) else ContinuousLinearMap.adjoint (L (s i)))

/-- Unfolding equation for `pairingOpList`. -/
theorem pairingOpList_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ) :
    pairingOpList L P s =
      (List.finRange (2 * m)).reverse.map fun i ↦
        (s i, if i < P i then L (s i) else ContinuousLinearMap.adjoint (L (s i))) :=
  rfl

@[simp]
theorem pairingOpList_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (P : Pairing 0) (s : Fin (2 * 0) → ℝ) :
    pairingOpList L P s = [] := by
  simp [pairingOpList_def]

theorem mem_pairingOpList {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ)
    {q : ℝ × (H →L[ℂ] H)} (hq : q ∈ pairingOpList L P s) :
    ∃ i : Fin (2 * m),
      q = (s i, if i < P i then L (s i) else ContinuousLinearMap.adjoint (L (s i))) := by
  rw [pairingOpList_def, List.mem_map] at hq
  rcases hq with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

@[simp]
theorem pairingOpList_map_fst {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ) :
    (pairingOpList L P s).map Prod.fst = (List.finRange (2 * m)).reverse.map s := by
  rw [pairingOpList_def, List.map_map]
  rfl

/-- Upper bound `(l.map f).prod ≤ C ^ l.length` when `0 ≤ f x ≤ C` for all `x ∈ l`. -/
theorem list_map_prod_le_pow {α : Type*} (l : List α) (f : α → ℝ) (C : ℝ)
    (hf0 : ∀ x ∈ l, 0 ≤ f x) (hfC : ∀ x ∈ l, f x ≤ C) :
    (l.map f).prod ≤ C ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hfC a List.mem_cons_self)
      (ih (fun x hx ↦ hf0 x (List.mem_cons_of_mem a hx))
          (fun x hx ↦ hfC x (List.mem_cons_of_mem a hx)))
      (List.prod_nonneg fun y hy ↦ by
        rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
        exact hf0 x (List.mem_cons_of_mem a hx))
      ((hf0 a List.mem_cons_self).trans (hfC a List.mem_cons_self))

theorem norm_pairingOpList_prod_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ)
    {C : ℝ} (hC : ∀ i : Fin (2 * m), ‖L (s i)‖ ≤ C) :
    ((pairingOpList L P s).map fun q ↦ ‖q.2‖).prod ≤ C ^ (2 * m) := by
  rw [pairingOpList_def, List.map_map]
  refine (list_map_prod_le_pow _ _ C (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq
    (by simp)
  dsimp only [Function.comp_apply]
  split_ifs
  · exact hC i
  · simpa only [ContinuousLinearMap.adjoint.norm_map] using hC i

theorem pairingOpList_pairwise_ge_of_strictMono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (P : Pairing m)
    {s : Fin (2 * m) → ℝ} (hs : StrictMono s) :
    (pairingOpList L P s).Pairwise (fun a b ↦ b.1 ≤ a.1) := by
  rw [pairingOpList_def, List.pairwise_map]
  have hrev : ((List.finRange (2 * m)).reverse).Pairwise (fun i j : Fin (2 * m) ↦ j < i) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange (2 * m)
  exact hrev.imp fun hji ↦ (hs hji).le

/-- Recursive permutation of `pairingOpList` along `pairingSuccEquiv`. -/
theorem pairingOpList_succ_perm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : ℝ → H →L[ℂ] H) {m : ℕ} (l : Fin (2 * m + 1)) (Q : Pairing m)
    (s' : Fin (2 * m + 1) → ℝ) (t : ℝ) :
    (pairingOpList L ((pairingSuccEquiv m).symm (l, Q)) (Fin.snoc s' t)).Perm
      ((t, ContinuousLinearMap.adjoint (L t)) :: (s' l, L (s' l)) ::
        pairingOpList L Q (Fin.removeNth l s')) := by
  set P := (pairingSuccEquiv m).symm (l, Q)
  let s : Fin (2 * (m + 1)) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) s' t
  let f : Fin (2 * (m + 1)) → ℝ × (H →L[ℂ] H) := fun i ↦
    (s i, if i < P i then L (s i) else ContinuousLinearMap.adjoint (L (s i)))
  have hperm_idx : (List.finRange (2 * (m + 1))).reverse.Perm
      (Fin.last (2 * m + 1) :: l.castSucc ::
        (List.finRange (2 * m)).reverse.map fun j ↦ (l.succAbove j).castSucc) := by
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun i ↦ ?_
    · exact List.nodup_reverse.2 (List.nodup_finRange _)
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
      · simp [(Fin.castSucc_ne_last l).symm]
      · simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and, Fin.castSucc_inj,
          not_exists]
        intro j h
        exact Fin.succAbove_ne l j h
      · refine List.Nodup.map (fun j₁ j₂ h ↦ l.succAbove_right_injective (Fin.castSucc_inj.1 h))
          (List.nodup_reverse.2 (List.nodup_finRange _))
    · simp only [List.mem_reverse, List.mem_finRange, List.mem_cons, List.mem_map, true_and,
        true_iff]
      obtain ⟨x, rfl⟩ := (pairSplitEquiv l).surjective i
      rcases x with a | j
      · fin_cases a
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
  have hmap := hperm_idx.map f
  rw [List.map_cons, List.map_cons, List.map_map] at hmap
  have hf_last : f (Fin.last (2 * m + 1)) = (t, ContinuousLinearMap.adjoint (L t)) := by
    dsimp only [f, s]
    rw [pairingSuccEquiv_symm_last]
    change (Fin.snoc (α := fun _ ↦ ℝ) s' t (Fin.last (2 * m + 1)),
      if Fin.last (2 * m + 1) < l.castSucc then _ else _) = _
    rw [Fin.snoc_last]
    split_ifs with hlt
    · exact absurd hlt (not_lt_of_gt (Fin.castSucc_lt_last l))
    · rfl
  have hf_l : f l.castSucc = (s' l, L (s' l)) := by
    dsimp only [f, s]
    rw [pairingSuccEquiv_symm_castSucc_self]
    change (Fin.snoc (α := fun _ ↦ ℝ) s' t l.castSucc,
      if l.castSucc < Fin.last (2 * m + 1) then _ else _) = _
    rw [Fin.snoc_castSucc]
    split_ifs with hlt
    · rfl
    · exact absurd (Fin.castSucc_lt_last l) hlt
  have hf_rest :
      (List.finRange (2 * m)).reverse.map (f ∘ fun j ↦ (l.succAbove j).castSucc) =
        pairingOpList L Q (Fin.removeNth l s') := by
    rw [pairingOpList_def]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, f, s, P, pairingSuccEquiv_symm_succAbove, Fin.snoc_castSucc,
      Fin.castSucc_lt_castSucc_iff, Fin.succAbove_lt_succAbove_iff, Fin.removeNth]
  rw [hf_last, hf_l, hf_rest] at hmap
  exact hmap

end Papers.arxiv_2607_25427
