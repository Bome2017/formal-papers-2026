module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "Computing Smith Forms
   Modulo $p^2$ of Sparse Matrices Faster Than Matrix Multiplication", arXiv:2607.05800,
   https://arxiv.org/abs/2607.05800. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05800.BenesNetwork
public import Papers.arxiv_2607_05800.ProbBounds
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beneš Rearrangeability and Generic Rank-Profile Preconditioning (Lemma 5.1)

This module proves Beneš rearrangeability for arbitrary dimension `n : ℕ` (even or odd) via
dihedral-orbit 2-coloring and derives the PRECONDSXS / generic rank-profile failure-probability
bounds via Schwartz–Zippel, establishing **Lemma 5.1 (`lem:global-preconditioner`,
`main.tex:846-855`)**:

- `exists_benes_signed_perm`: every permutation `π ∈ S_n` is realized up to signs by `benesMat n θ`.
- `exists_nonsingular_submatrix_of_le_rank`: every `M ∈ F^{n × n}` of rank `≥ r` contains a
  nonsingular `r × r` submatrix.
- `precondsxs_benes_failProb_le`: leading `r × r` block of `benesMat n θ₁ * M * benesMat n θ₂` is
  nonsingular with failure probability `≤ 12 * r * Nat.clog 2 n / |F|`.
- `generic_rank_profile_benes_failProb_le`: simultaneous generic rank profile through `a ≤ rank M`
  with failure probability `≤ 6 * a * (a + 1) * Nat.clog 2 n / |F|`.
- `global_rank_profile_preconditioner`: **Lemma 5.1** over an extension `ResField p f` of degree
  `O(log n + log(1/ε))` with unimodular lifts over `GR(p^2, d)` and `O(n s log n)` application.
-/

public section

namespace Papers.arxiv_2607_05800

open Cslib Cslib.FreeM Matrix BigOperators

/-! ### Signed permutation matrices and dihedral-orbit 2-coloring -/

/-- Signed permutation matrix associated with permutation `π : Equiv.Perm (Fin n)` and signs
`σ : Fin n → Bool`: entry `(π j, j)` is `1` if `σ j` and `-1` otherwise. -/
def signedPermMatrix {R : Type*} [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin n)) (σ : Fin n → Bool) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c => if r = π c then (if σ c then 1 else -1) else 0

/-- Product of two signed permutation matrices is a signed permutation matrix for `π₁ * π₂`. -/
theorem signedPermMatrix_mul {R : Type*} [CommRing R] {n : ℕ}
    (π₁ π₂ : Equiv.Perm (Fin n)) (σ₁ σ₂ : Fin n → Bool) :
    signedPermMatrix (R := R) π₁ σ₁ * signedPermMatrix (R := R) π₂ σ₂ =
      signedPermMatrix (R := R) (π₁ * π₂) (fun j => !(σ₁ (π₂ j) != σ₂ j)) := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single (π₂ c)]
  · simp only [signedPermMatrix, Matrix.of_apply, ite_true]
    by_cases h : r = (π₁ * π₂) c
    · have h' : r = π₁ (π₂ c) := h
      rw [ite_eq_left h', ite_eq_left h]
      rcases Bool.eq_false_or_eq_true (σ₁ (π₂ c)) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (σ₂ c) with h2 | h2 <;> simp [h1, h2]
    · have h' : r ≠ π₁ (π₂ c) := h
      rw [ite_eq_right h', ite_eq_right h, zero_mul]
  · intro k _ hk
    simp only [signedPermMatrix, Matrix.of_apply, ite_eq_right hk, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem involution_prod_inv {V : Type*} (α β : Equiv.Perm V)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x) :
    (β * α)⁻¹ = α * β := by
  apply inv_eq_iff_mul_eq_one.mpr
  ext z
  simp [Equiv.Perm.mul_apply, hα, hβ]

private theorem involution_zpow_conj {V : Type*} (α β : Equiv.Perm V)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x) :
    ∀ (j : ℤ) (x : V), α (((β * α) ^ j) x) = ((β * α) ^ (-j)) (α x) := by
  let g : Equiv.Perm V := β * α
  have hginv : g⁻¹ = α * β := involution_prod_inv α β hα hβ
  have hstep1 : ∀ y, α (g y) = g⁻¹ (α y) := by
    intro y; rw [hginv]; simp [g]
  have hstep_inv : ∀ y, α (g⁻¹ y) = g (α y) := by
    intro y; rw [hginv]; simp [g, hα]
  intro j
  induction j using Int.induction_on with
  | zero => intro x; simp
  | succ n ihn =>
      intro x
      change α ((g ^ ((n : ℤ) + 1)) x) = (g ^ (-((n : ℤ) + 1))) (α x)
      rw [zpow_add_one, Equiv.Perm.mul_apply, ihn, hstep1, neg_add, zpow_add, zpow_neg_one,
        Equiv.Perm.mul_apply]
  | pred n ihn =>
      intro x
      change α ((g ^ (-(n : ℤ) - 1)) x) = (g ^ (-(-(n : ℤ) - 1))) (α x)
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ihn, hstep_inv]
      have h1 : -(-(n : ℤ) - 1) = (n : ℤ) + 1 := by ring
      have h2 : -(-(n : ℤ)) = (n : ℤ) := neg_neg _
      rw [h1, h2]
      change (g ^ (n : ℤ)) (g (α x)) = (g ^ ((n : ℤ) + 1)) (α x)
      rw [zpow_add_one]; rfl

private theorem involution_zpow_mem {V : Type*} {S : Finset V} (α β : Equiv.Perm V)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hαS : ∀ x ∈ S, α x ∈ S) (hβS : ∀ x ∈ S, β x ∈ S) :
    ∀ (j : ℤ) {x : V}, x ∈ S → ((β * α) ^ j) x ∈ S := by
  let g : Equiv.Perm V := β * α
  have hginv : g⁻¹ = α * β := involution_prod_inv α β hα hβ
  have h1 : ∀ {x}, x ∈ S → g x ∈ S := fun hx => hβS _ (hαS _ hx)
  have hinv : ∀ {x}, x ∈ S → g⁻¹ x ∈ S := fun hx => by
    rw [hginv]; exact hαS _ (hβS _ hx)
  intro j
  induction j using Int.induction_on with
  | zero => intro x hx; simpa using hx
  | succ n ihn =>
      intro x hx
      change (g ^ ((n : ℤ) + 1)) x ∈ S
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact h1 (ihn hx)
  | pred n ihn =>
      intro x hx
      change (g ^ (-(n : ℤ) - 1)) x ∈ S
      have heq : -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) := by ring
      rw [heq, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact hinv (ihn hx)

private theorem perm_period_spec {V : Type*} [Finite V] (g : Equiv.Perm V) (x₀ : V) :
    ∃ L : ℕ, 0 < L ∧ (g ^ (L : ℤ)) x₀ = x₀ ∧
      (∀ j : ℕ, 0 < j → j < L → (g ^ (j : ℤ)) x₀ ≠ x₀) ∧
      (∀ a b : ℤ, a % (L : ℤ) = b % (L : ℤ) → (g ^ a) x₀ = (g ^ b) x₀) ∧
      (∀ i j : Fin L, (g ^ (i.1 : ℤ)) x₀ = (g ^ (j.1 : ℤ)) x₀ → i = j) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hex : ∃ n : ℕ, 0 < n ∧ (g ^ (n : ℤ)) x₀ = x₀ :=
    ⟨orderOf g, orderOf_pos g, by
      rw [zpow_natCast, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
  classical
  let L := Nat.find hex
  have hL := Nat.find_spec hex
  have hLpos : 0 < L := hL.1
  have hLg : (g ^ (L : ℤ)) x₀ = x₀ := hL.2
  have hLmin : ∀ j : ℕ, 0 < j → j < L → (g ^ (j : ℤ)) x₀ ≠ x₀ :=
    fun j hj hlt heq => Nat.find_min hex hlt ⟨hj, heq⟩
  have hpow_mod : ∀ a b : ℤ, a % (L : ℤ) = b % (L : ℤ) → (g ^ a) x₀ = (g ^ b) x₀ := by
    have hmulL : ∀ q : ℤ, (g ^ ((L : ℤ) * q)) x₀ = x₀ := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ m ihm =>
          rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, hLg, ihm]
      | pred m ihm =>
          have hinvL : (g ^ (-(L : ℤ))) x₀ = x₀ := by
            have := congrArg (g ^ (-(L : ℤ))) hLg
            simpa [← Equiv.Perm.mul_apply, ← zpow_add] using this.symm
          rw [mul_sub, mul_one, zpow_sub, Equiv.Perm.mul_apply, ← zpow_neg, hinvL, ihm]
    intro a b hmod
    have ha := Int.emod_add_mul_ediv a (L : ℤ)
    have hb := Int.emod_add_mul_ediv b (L : ℤ)
    have hab : a = (L : ℤ) * (a / (L : ℤ) - b / (L : ℤ)) + b := by linarith
    rw [hab, zpow_add, Equiv.Perm.mul_apply]
    have hcomm : (g ^ ((L : ℤ) * (a / (L : ℤ) - b / (L : ℤ)))) ((g ^ b) x₀) =
        (g ^ b) ((g ^ ((L : ℤ) * (a / (L : ℤ) - b / (L : ℤ)))) x₀) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add, add_comm]
    rw [hcomm, hmulL]
  have hinj : ∀ i j : Fin L, (g ^ (i.1 : ℤ)) x₀ = (g ^ (j.1 : ℤ)) x₀ → i = j := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    have hdiff : (g ^ ((j.1 - i.1 : ℕ) : ℤ)) x₀ = x₀ := by
      have := congrArg (g ^ (-(i.1 : ℤ))) hij
      simp only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq] at this
      have heq : -(i.1 : ℤ) + (j.1 : ℤ) = ((j.1 - i.1 : ℕ) : ℤ) := by omega
      rw [heq] at this
      exact this.symm
    exact hLmin (j.1 - i.1) (by omega) (by omega) hdiff
  exact ⟨L, hLpos, hLg, hLmin, hpow_mod, hinj⟩

/-- Dihedral-orbit 2-coloring of two involutions `α, β` on a finite type `V` where `α` has at most
one fixed point and `β` has at most one fixed point: there exists `color : V → Bool` reversing on
every non-trivial `α`-edge and `β`-edge and taking `true` on any fixed point of `α` or `β`. -/
private theorem exists_involution_two_coloring {V : Type*} [Finite V]
    (α β : Equiv.Perm V)
    (hα : ∀ x, α (α x) = x) (hβ : ∀ x, β (β x) = x)
    (hα_uniq : ∀ x y, α x = x → α y = y → x = y)
    (hβ_uniq : ∀ x y, β x = x → β y = y → x = y) :
    ∃ color : V → Bool,
      (∀ x, α x ≠ x → color (α x) = !color x) ∧
      (∀ x, β x ≠ x → color (β x) = !color x) ∧
      (∀ x, α x = x ∨ β x = x → color x = true) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  suffices hS : ∀ (k : ℕ) (S : Finset V), S.card ≤ k →
      (∀ x ∈ S, α x ∈ S) → (∀ x ∈ S, β x ∈ S) →
      ∃ color : V → Bool,
        (∀ x ∈ S, α x ≠ x → color (α x) = !color x) ∧
        (∀ x ∈ S, β x ≠ x → color (β x) = !color x) ∧
        (∀ x ∈ S, α x = x ∨ β x = x → color x = true) by
    obtain ⟨c, h1, h2, h3⟩ := hS (Fintype.card V) Finset.univ (by simp)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    exact ⟨c, fun x hx => h1 x (Finset.mem_univ x) hx, fun x hx => h2 x (Finset.mem_univ x) hx,
      fun x hx => h3 x (Finset.mem_univ x) hx⟩
  intro k
  induction k with
  | zero =>
      intro S hcard _ _
      have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hempty
      exact ⟨fun _ => true, by simp, by simp, by simp⟩
  | succ k ih =>
      intro S hcard hαS hβS
      by_cases hSne : S = ∅
      · subst hSne; exact ⟨fun _ => true, by simp, by simp, by simp⟩
      set g : Equiv.Perm V := β * α
      have hg_inv_conj : ∀ (j : ℤ) (x : V), α ((g ^ j) x) = (g ^ (-j)) (α x) :=
        involution_zpow_conj α β hα hβ
      have hgS : ∀ (j : ℤ) {x : V}, x ∈ S → (g ^ j) x ∈ S :=
        involution_zpow_mem α β hα hβ hαS hβS
      have hβ_eq_gα : ∀ y, β y = g (α y) := fun y => by
        change β y = β (α (α y)); rw [hα]
      have hg_step : ∀ (a : ℤ) (x : V), g ((g ^ a) x) = (g ^ (1 + a)) x := fun a x => by
        rw [zpow_add, zpow_one]; rfl
      -- Case 1: `α` has a fixed point `x₀ ∈ S`
      by_cases hexα : ∃ x₀ ∈ S, α x₀ = x₀
      · obtain ⟨x₀, hx₀S, hαx₀⟩ := hexα
        obtain ⟨L, hLpos, hLg, hLmin, hpow_mod, hinj⟩ := perm_period_spec g x₀
        have hLodd : L % 2 = 1 := by
          by_contra hev
          have hfix : α ((g ^ ((L / 2 : ℕ) : ℤ)) x₀) = (g ^ ((L / 2 : ℕ) : ℤ)) x₀ := by
            rw [hg_inv_conj, hαx₀]
            apply hpow_mod
            have h1 : (-((L / 2 : ℕ) : ℤ)) % (L : ℤ) =
                ((-((L / 2 : ℕ) : ℤ)) + (L : ℤ)) % (L : ℤ) := (Int.add_emod_right _ _).symm
            rw [h1]
            congr 1
            omega
          exact hLmin (L / 2) (by omega) (by omega) (hα_uniq _ _ hfix hαx₀)
        set m := L / 2
        have hL_eq : L = 2 * m + 1 := by omega
        set orb : Finset V := Finset.univ.image fun j : Fin L => (g ^ (j.1 : ℤ)) x₀
        have horb_sub : orb ⊆ S := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hgS _ hx₀S
        have horb_ne : orb.Nonempty :=
          ⟨x₀, Finset.mem_image.mpr ⟨⟨0, hLpos⟩, Finset.mem_univ _, by simp⟩⟩
        have horb_α : ∀ y ∈ orb, α y ∈ orb := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          rw [hg_inv_conj, hαx₀]
          by_cases hj0 : j.1 = 0
          · rw [hj0]; simp only [Nat.cast_zero, neg_zero]
            exact Finset.mem_image.mpr ⟨⟨0, hLpos⟩, Finset.mem_univ _, by simp⟩
          · refine Finset.mem_image.mpr ⟨⟨L - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
            apply hpow_mod
            have h1 : ((L - j.1 : ℕ) : ℤ) = -(j.1 : ℤ) + (L : ℤ) := by omega
            rw [h1, Int.add_emod_right]
        have horb_β : ∀ y ∈ orb, β y ∈ orb := by
          intro y hy
          rw [hβ_eq_gα]
          rcases Finset.mem_image.mp (horb_α y hy) with ⟨j, _, hj⟩
          rw [← hj, hg_step]
          refine Finset.mem_image.mpr ⟨⟨(j.1 + 1) % L, Nat.mod_lt _ hLpos⟩, Finset.mem_univ _, ?_⟩
          apply hpow_mod
          have hmd : (((j.1 + 1) % L : ℕ) : ℤ) + (L : ℤ) * (((j.1 + 1) / L : ℕ) : ℤ) =
              1 + (j.1 : ℤ) := by
            have := Nat.mod_add_div (j.1 + 1) L
            omega
          rw [← hmd, Int.add_mul_emod_self_left]
        set S' := S \ orb
        have hS'card : S'.card ≤ k := by
          have hadd := Finset.card_sdiff_add_card_eq_card horb_sub
          have hpos : 0 < orb.card := horb_ne.card_pos
          change (S \ orb).card ≤ k
          omega
        have hαS' : ∀ x ∈ S', α x ∈ S' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxn⟩
          exact Finset.mem_sdiff.mpr ⟨hαS x hxS, fun h => hxn (by simpa [hα] using horb_α _ h)⟩
        have hβS' : ∀ x ∈ S', β x ∈ S' := by
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxn⟩
          exact Finset.mem_sdiff.mpr ⟨hβS x hxS, fun h => hxn (by simpa [hβ] using horb_β _ h)⟩
        obtain ⟨c', hc'α, hc'β, hc'fix⟩ := ih S' hS'card hαS' hβS'
        let cOrb : Fin L → Bool := fun j => decide (j.1 = 0 ∨ m + 1 ≤ j.1)
        let color : V → Bool := fun y =>
          if hy : y ∈ orb then cOrb (Finset.mem_image.mp hy).choose else c' y
        have hcolor_orb : ∀ j : Fin L, color ((g ^ (j.1 : ℤ)) x₀) = cOrb j := by
          intro j
          have hmem : (g ^ (j.1 : ℤ)) x₀ ∈ orb :=
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          simp only [color, dite_eq_left hmem]
          rw [hinj _ j (Finset.mem_image.mp hmem).choose_spec.2]
        refine ⟨color, ?_, ?_, ?_⟩
        · intro x hxS hne
          by_cases hxo : x ∈ orb
          · rcases Finset.mem_image.mp hxo with ⟨j, _, rfl⟩
            have hj0 : j.1 ≠ 0 := fun h => hne (by rw [h]; simpa using hαx₀)
            have hαj : α ((g ^ (j.1 : ℤ)) x₀) = (g ^ ((L - j.1 : ℕ) : ℤ)) x₀ := by
              rw [hg_inv_conj, hαx₀]
              apply hpow_mod
              have h1 : ((L - j.1 : ℕ) : ℤ) = -(j.1 : ℤ) + (L : ℤ) := by omega
              rw [h1, Int.add_emod_right]
            rw [hαj, hcolor_orb ⟨L - j.1, by omega⟩, hcolor_orb j]
            simp only [cOrb]
            by_cases hjm : j.1 ≤ m
            · have h1 : ¬ (j.1 = 0 ∨ m + 1 ≤ j.1) := by omega
              have h2 : L - j.1 = 0 ∨ m + 1 ≤ L - j.1 := Or.inr (by omega)
              rw [decide_eq_true h2, decide_eq_false h1]; rfl
            · have h1 : j.1 = 0 ∨ m + 1 ≤ j.1 := Or.inr (by omega)
              have h2 : ¬ (L - j.1 = 0 ∨ m + 1 ≤ L - j.1) := by omega
              rw [decide_eq_false h2, decide_eq_true h1]; rfl
          · have hx' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxo⟩
            have hαx' : α x ∉ orb := (Finset.mem_sdiff.mp (hαS' x hx')).2
            simp only [color, dite_eq_right hxo, dite_eq_right hαx']
            exact hc'α x hx' hne
        · intro x hxS hne
          by_cases hxo : x ∈ orb
          · rcases Finset.mem_image.mp hxo with ⟨j, _, rfl⟩
            have hβj_eq : β ((g ^ (j.1 : ℤ)) x₀) = (g ^ (((L + 1 - j.1) % L : ℕ) : ℤ)) x₀ := by
              rw [hβ_eq_gα, hg_inv_conj, hαx₀, hg_step]
              apply hpow_mod
              have hmd : (((L + 1 - j.1) % L : ℕ) : ℤ) +
                  (L : ℤ) * (((L + 1 - j.1) / L : ℕ) : ℤ) = (1 + -(j.1 : ℤ)) + (L : ℤ) := by
                have := Nat.mod_add_div (L + 1 - j.1) L
                omega
              have h1 : (1 + -(j.1 : ℤ)) % (L : ℤ) = ((1 + -(j.1 : ℤ)) + (L : ℤ)) % (L : ℤ) :=
                (Int.add_emod_right _ _).symm
              rw [h1, ← hmd, Int.add_mul_emod_self_left]
            have hj_not_m1 : j.1 ≠ m + 1 := by
              intro h; apply hne
              rw [hβj_eq, h]
              have hmod : (L + 1 - (m + 1)) % L = m + 1 := by
                have heq : L + 1 - (m + 1) = m + 1 := by omega
                rw [heq]; exact Nat.mod_eq_of_lt (by omega)
              rw [hmod]
            rw [hβj_eq, hcolor_orb ⟨(L + 1 - j.1) % L, Nat.mod_lt _ hLpos⟩, hcolor_orb j]
            simp only [cOrb]
            by_cases hm0 : m = 0
            · exfalso
              have hL1 : L = 1 := by omega
              have hj0 : j.1 = 0 := by omega
              have hfix0 : β ((g ^ (j.1 : ℤ)) x₀) = (g ^ (j.1 : ℤ)) x₀ := by
                rw [hβj_eq, hj0, hL1]
              exact hne hfix0
            · by_cases hj0 : j.1 = 0
              · have hmod : (L + 1 - j.1) % L = 1 := by
                  rw [hj0, Nat.sub_zero]
                  have heq : L + 1 = 1 + L := by omega
                  rw [heq, Nat.add_mod_right]
                  exact Nat.mod_eq_of_lt (by omega)
                have h1 : j.1 = 0 ∨ m + 1 ≤ j.1 := Or.inl hj0
                have h2 : ¬ ((L + 1 - j.1) % L = 0 ∨ m + 1 ≤ (L + 1 - j.1) % L) := by omega
                rw [decide_eq_false h2, decide_eq_true h1]; rfl
              · by_cases hj1 : j.1 = 1
                · have hmod : (L + 1 - j.1) % L = 0 := by
                    rw [hj1, Nat.add_sub_cancel, Nat.mod_self]
                  have h1 : ¬ (j.1 = 0 ∨ m + 1 ≤ j.1) := by omega
                  have h2 : (L + 1 - j.1) % L = 0 ∨ m + 1 ≤ (L + 1 - j.1) % L := Or.inl hmod
                  rw [decide_eq_true h2, decide_eq_false h1]; rfl
                · have hjlt : j.1 < L := j.2
                  have hmod : (L + 1 - j.1) % L = L + 1 - j.1 := Nat.mod_eq_of_lt (by omega)
                  by_cases hjm : j.1 ≤ m
                  · have h1 : ¬ (j.1 = 0 ∨ m + 1 ≤ j.1) := by omega
                    have h2 : (L + 1 - j.1) % L = 0 ∨ m + 1 ≤ (L + 1 - j.1) % L :=
                      Or.inr (by omega)
                    rw [decide_eq_true h2, decide_eq_false h1]; rfl
                  · have h1 : j.1 = 0 ∨ m + 1 ≤ j.1 := Or.inr (by omega)
                    have h2 : ¬ ((L + 1 - j.1) % L = 0 ∨ m + 1 ≤ (L + 1 - j.1) % L) := by omega
                    rw [decide_eq_false h2, decide_eq_true h1]; rfl
          · have hx' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxo⟩
            have hβx' : β x ∉ orb := (Finset.mem_sdiff.mp (hβS' x hx')).2
            simp only [color, dite_eq_right hxo, dite_eq_right hβx']
            exact hc'β x hx' hne
        · intro x hxS hfix
          by_cases hxo : x ∈ orb
          · rcases Finset.mem_image.mp hxo with ⟨j, _, rfl⟩
            rw [hcolor_orb j]
            simp only [cOrb, decide_eq_true_eq]
            rcases hfix with hαf | hβf
            · left
              have heq := hα_uniq _ _ hαf hαx₀
              by_contra hj0
              exact hLmin j.1 (by omega) j.2 heq
            · by_cases hm0 : m = 0
              · left; omega
              · right
                have hβm1 : β ((g ^ ((m + 1 : ℕ) : ℤ)) x₀) = (g ^ ((m + 1 : ℕ) : ℤ)) x₀ := by
                  rw [hβ_eq_gα, hg_inv_conj, hαx₀, hg_step]
                  apply hpow_mod
                  have h1 : (1 + -((m + 1 : ℕ) : ℤ)) % (L : ℤ) =
                      ((1 + -((m + 1 : ℕ) : ℤ)) + (L : ℤ)) % (L : ℤ) :=
                    (Int.add_emod_right _ _).symm
                  rw [h1]
                  congr 1; omega
                have heq := hβ_uniq _ _ hβf hβm1
                have hj := hinj j ⟨m + 1, by omega⟩ heq
                have hv : j.1 = m + 1 := congrArg Fin.val hj
                omega
          · have hx' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxo⟩
            simp only [color, dite_eq_right hxo]
            exact hc'fix x hx' hfix
      -- Case 2: `α` has no fixed point in `S`, check if `β` has a fixed point in `S`
      · by_cases hexβ : ∃ y₀ ∈ S, β y₀ = y₀
        · -- Impossible: the `α * β`-orbit of `y₀` has odd size `2m+1` and contains an `α`-fixpoint
          exfalso
          obtain ⟨y₀, hy₀S, hβy₀⟩ := hexβ
          set g' : Equiv.Perm V := α * β
          have hg'_conj := involution_zpow_conj β α hβ hα
          have hg'S := involution_zpow_mem β α hβ hα hβS hαS
          have hα_eq_g'β : ∀ y, α y = g' (β y) := fun y => by
            change α y = α (β (β y)); rw [hβ]
          have hg'_step : ∀ (a : ℤ) (x : V), g' ((g' ^ a) x) = (g' ^ (1 + a)) x := fun a x => by
            rw [zpow_add, zpow_one]; rfl
          obtain ⟨L, hLpos, _, hLmin, hpow_mod, _⟩ := perm_period_spec g' y₀
          have hLodd : L % 2 = 1 := by
            by_contra hev
            have hfix : β ((g' ^ ((L / 2 : ℕ) : ℤ)) y₀) = (g' ^ ((L / 2 : ℕ) : ℤ)) y₀ := by
              rw [hg'_conj, hβy₀]
              apply hpow_mod
              have h1 : (-((L / 2 : ℕ) : ℤ)) % (L : ℤ) =
                  ((-((L / 2 : ℕ) : ℤ)) + (L : ℤ)) % (L : ℤ) := (Int.add_emod_right _ _).symm
              rw [h1]; congr 1; omega
            exact hLmin (L / 2) (by omega) (by omega) (hβ_uniq _ _ hfix hβy₀)
          set m := L / 2
          have hα_fix : α ((g' ^ ((m + 1 : ℕ) : ℤ)) y₀) = (g' ^ ((m + 1 : ℕ) : ℤ)) y₀ := by
            rw [hα_eq_g'β, hg'_conj, hβy₀, hg'_step]
            apply hpow_mod
            have h1 : (1 + -((m + 1 : ℕ) : ℤ)) % (L : ℤ) =
                ((1 + -((m + 1 : ℕ) : ℤ)) + (L : ℤ)) % (L : ℤ) := (Int.add_emod_right _ _).symm
            rw [h1]; congr 1; omega
          exact hexα ⟨(g' ^ ((m + 1 : ℕ) : ℤ)) y₀, hg'S _ hy₀S, hα_fix⟩
        -- Case 3: Neither `α` nor `β` has a fixed point in `S`
        · obtain ⟨x₀, hx₀S⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
          obtain ⟨L, hLpos, hLg, _, _, _⟩ := perm_period_spec g x₀
          set T : Finset V := Finset.univ.image fun j : Fin L => (g ^ (j.1 : ℤ)) x₀
          set T' : Finset V := T.image α
          have hT_sub : T ⊆ S := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hgS _ hx₀S
          have hT'_sub : T' ⊆ S := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩; exact hαS _ (hT_sub hz)
          have hT_closed_g : ∀ y ∈ T, g y ∈ T := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
            refine Finset.mem_image.mpr ⟨⟨(j.1 + 1) % L, Nat.mod_lt _ hLpos⟩, Finset.mem_univ _, ?_⟩
            rw [hg_step]
            dsimp only
            by_cases hlt : j.1 + 1 < L
            · rw [Nat.mod_eq_of_lt hlt]; congr 2; omega
            · have heq : j.1 + 1 = L := by omega
              rw [heq, Nat.mod_self, Nat.cast_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
              have h1 : (1 + (j.1 : ℤ)) = (L : ℤ) := by omega
              rw [h1, hLg]
          have hdisj : Disjoint T T' := by
            rw [Finset.disjoint_left]
            intro y hyT hyT'
            rcases Finset.mem_image.mp hyT with ⟨j, _, rfl⟩
            rcases Finset.mem_image.mp hyT' with ⟨z, hzT, hαz⟩
            rcases Finset.mem_image.mp hzT with ⟨i, _, rfl⟩
            have hα0 : α x₀ = (g ^ ((i.1 + j.1 : ℕ) : ℤ)) x₀ := by
              rw [hg_inv_conj] at hαz
              have h1 := congrArg (g ^ (i.1 : ℤ)) hαz
              have hlhs : (g ^ (i.1 : ℤ)) ((g ^ (-(i.1 : ℤ))) (α x₀)) = α x₀ := by
                rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]
                rfl
              have hrhs : (g ^ (i.1 : ℤ)) ((g ^ (j.1 : ℤ)) x₀) =
                  (g ^ ((i.1 + j.1 : ℕ) : ℤ)) x₀ := by
                rw [← Equiv.Perm.mul_apply, ← zpow_add, Nat.cast_add]
              rw [hlhs, hrhs] at h1
              exact h1
            set d := i.1 + j.1
            by_cases hev : d % 2 = 0
            · have hfix : α ((g ^ ((d / 2 : ℕ) : ℤ)) x₀) = (g ^ ((d / 2 : ℕ) : ℤ)) x₀ := by
                rw [hg_inv_conj, hα0, ← Equiv.Perm.mul_apply, ← zpow_add]
                congr 2; omega
              exact hexα ⟨_, hgS _ hx₀S, hfix⟩
            · have hfix : β (α ((g ^ ((d / 2 : ℕ) : ℤ)) x₀)) = α ((g ^ ((d / 2 : ℕ) : ℤ)) x₀) := by
                have h1 : β (α ((g ^ ((d / 2 : ℕ) : ℤ)) x₀)) = g ((g ^ ((d / 2 : ℕ) : ℤ)) x₀) :=
                  rfl
                rw [h1, hg_step, hg_inv_conj, hα0, ← Equiv.Perm.mul_apply, ← zpow_add]
                congr 2; omega
              exact hexβ ⟨_, hαS _ (hgS _ hx₀S), hfix⟩
          have hα_swaps : ∀ y, (y ∈ T → α y ∈ T') ∧ (y ∈ T' → α y ∈ T) := by
            intro y
            refine ⟨fun hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩, fun hy => ?_⟩
            rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
            rwa [hα]
          have hβ_swaps : ∀ y, (y ∈ T → β y ∈ T') ∧ (y ∈ T' → β y ∈ T) := by
            intro y
            constructor
            · intro hy
              have hginvT : g⁻¹ y ∈ T := by
                rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
                have hinv_step : ∀ a : ℤ, g⁻¹ ((g ^ (1 + a)) x₀) = (g ^ a) x₀ := fun a => by
                  rw [← hg_step, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
                by_cases hj0 : j.1 = 0
                · refine Finset.mem_image.mpr ⟨⟨L - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                  rw [hj0, Nat.cast_zero, zpow_zero, Equiv.Perm.coe_one, id_eq]
                  have h1 := congrArg (fun z => g⁻¹ z) hLg
                  have hL1 : (L : ℤ) = 1 + ((L - 1 : ℕ) : ℤ) := by omega
                  rw [hL1, hinv_step] at h1
                  exact h1
                · refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
                  have hj1 : (j.1 : ℤ) = 1 + ((j.1 - 1 : ℕ) : ℤ) := by omega
                  rw [hj1, hinv_step]
              have hβeq : β y = α (g⁻¹ y) := by
                rw [involution_prod_inv α β hα hβ]; simp [hα]
              rw [hβeq]
              exact (hα_swaps _).1 hginvT
            · intro hy
              rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
              exact hT_closed_g z hz
          set U := T ∪ T'
          have hU_sub : U ⊆ S := Finset.union_subset hT_sub hT'_sub
          have hU_ne : U.Nonempty := ⟨x₀, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨0, hLpos⟩, Finset.mem_univ _, by simp⟩)⟩
          set S' := S \ U
          have hS'card : S'.card ≤ k := by
            have := Finset.card_sdiff_add_card_eq_card hU_sub
            have hpos : 0 < U.card := hU_ne.card_pos
            change (S \ U).card ≤ k
            omega
          have hαS' : ∀ x ∈ S', α x ∈ S' := by
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxn⟩
            refine Finset.mem_sdiff.mpr ⟨hαS x hxS, fun h => hxn ?_⟩
            rcases Finset.mem_union.mp h with hT | hT'
            · exact Finset.mem_union_right _ (by simpa [hα] using (hα_swaps _).1 hT)
            · exact Finset.mem_union_left _ (by simpa [hα] using (hα_swaps _).2 hT')
          have hβS' : ∀ x ∈ S', β x ∈ S' := by
            intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxn⟩
            refine Finset.mem_sdiff.mpr ⟨hβS x hxS, fun h => hxn ?_⟩
            rcases Finset.mem_union.mp h with hT | hT'
            · exact Finset.mem_union_right _ (by simpa [hβ] using (hβ_swaps _).1 hT)
            · exact Finset.mem_union_left _ (by simpa [hβ] using (hβ_swaps _).2 hT')
          obtain ⟨c', hc'α, hc'β, _⟩ := ih S' hS'card hαS' hβS'
          let color : V → Bool := fun y =>
            if y ∈ T then true else if y ∈ T' then false else c' y
          refine ⟨color, ?_, ?_, ?_⟩
          · intro x hxS hne
            by_cases hxT : x ∈ T
            · have hαT' : α x ∈ T' := (hα_swaps x).1 hxT
              have hαnT : α x ∉ T := Finset.disjoint_right.mp hdisj hαT'
              simp [color, hxT, hαT', hαnT]
            · by_cases hxT' : x ∈ T'
              · have hαT : α x ∈ T := (hα_swaps x).2 hxT'
                simp [color, hxT, hxT', hαT]
              · have hx' : x ∈ S' :=
                  Finset.mem_sdiff.mpr ⟨hxS, fun h => (Finset.mem_union.mp h).elim hxT hxT'⟩
                have hαnU : α x ∉ U := (Finset.mem_sdiff.mp (hαS' x hx')).2
                have hαnT : α x ∉ T := fun h => hαnU (Finset.mem_union_left _ h)
                have hαnT' : α x ∉ T' := fun h => hαnU (Finset.mem_union_right _ h)
                simp only [color, ite_eq_right hxT, ite_eq_right hxT', ite_eq_right hαnT,
                  ite_eq_right hαnT']
                exact hc'α x hx' hne
          · intro x hxS hne
            by_cases hxT : x ∈ T
            · have hβT' : β x ∈ T' := (hβ_swaps x).1 hxT
              have hβnT : β x ∉ T := Finset.disjoint_right.mp hdisj hβT'
              simp [color, hxT, hβT', hβnT]
            · by_cases hxT' : x ∈ T'
              · have hβT : β x ∈ T := (hβ_swaps x).2 hxT'
                simp [color, hxT, hxT', hβT]
              · have hx' : x ∈ S' :=
                  Finset.mem_sdiff.mpr ⟨hxS, fun h => (Finset.mem_union.mp h).elim hxT hxT'⟩
                have hβnU : β x ∉ U := (Finset.mem_sdiff.mp (hβS' x hx')).2
                have hβnT : β x ∉ T := fun h => hβnU (Finset.mem_union_left _ h)
                have hβnT' : β x ∉ T' := fun h => hβnU (Finset.mem_union_right _ h)
                simp only [color, ite_eq_right hxT, ite_eq_right hxT', ite_eq_right hβnT,
                  ite_eq_right hβnT']
                exact hc'β x hx' hne
          · intro x hxS hfix
            rcases hfix with hαf | hβf
            · exact (hexα ⟨x, hxS, hαf⟩).elim
            · exact (hexβ ⟨x, hxS, hβf⟩).elim

/-- **Beneš rearrangeability over any commutative ring `R`**: for every `n : ℕ` and every
permutation `π ∈ S_n`, there exist switch parameters `θ` and sign vector `σ` such that
`benesMat n θ = signedPermMatrix π σ`. -/
theorem exists_benes_signed_perm {R : Type*} [CommRing R] (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ (θ : Fin (benesParamCount n) → R) (σ : Fin n → Bool),
      benesMat n θ = signedPermMatrix π σ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n < 2
    · refine ⟨fun _ => 0, fun _ => true, ?_⟩
      rw [benesMat_lt_two h1]
      ext r c
      have hrc : r = c := Fin.ext (by omega)
      have hπ : π c = c := Fin.ext (by omega)
      subst hrc
      simp [signedPermMatrix, hπ]
    · by_cases h2 : n = 2
      · subst h2
        by_cases hπ0 : π 0 = 0
        · have hπ1 : π 1 = 1 := by
            have hne := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
            rw [hπ0] at hne
            have hcases : (π 1).1 = 0 ∨ (π 1).1 = 1 := by omega
            rcases hcases with h0 | h1'
            · exact (hne (Fin.ext h0)).elim
            · exact Fin.ext h1'
          refine ⟨fun _ => 0, fun _ => true, ?_⟩
          rw [benesMat_two, shear2_zero]
          ext r c
          fin_cases r <;> fin_cases c <;> simp [signedPermMatrix, hπ0, hπ1]
        · have hπ0' : π 0 = 1 := by
            have hcases : (π 0).1 = 0 ∨ (π 0).1 = 1 := by omega
            rcases hcases with h0 | h1'
            · exact (hπ0 (Fin.ext h0)).elim
            · exact Fin.ext h1'
          have hπ1 : π 1 = 0 := by
            have hne := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
            rw [hπ0'] at hne
            have hcases : (π 1).1 = 0 ∨ (π 1).1 = 1 := by omega
            rcases hcases with h0 | h1'
            · exact Fin.ext h0
            · exact (hne (Fin.ext h1')).elim
          refine ⟨fun i => if i.1 = 0 then (1 : R) else -1,
            fun c => if c = 0 then false else true, ?_⟩
          rw [benesMat_two]
          have h0 : (Fin.cast benesParamCount_two.symm (0 : Fin 2)).1 = 0 := rfl
          have h1' : (Fin.cast benesParamCount_two.symm (1 : Fin 2)).1 = 1 := rfl
          simp only [h0, h1', ite_true, show ¬ (1 = 0) from by decide, ite_false]
          rw [shear2_swap]
          ext r c
          fin_cases r <;> fin_cases c <;> simp [signedPermMatrix, hπ0', hπ1]
      · have hn : 3 ≤ n := by omega
        let pfFun : Fin n → Fin n := fun k =>
          if h : k.1 < 2 * (n / 2) then
            if hev : k.1 % 2 = 0 then ⟨k.1 + 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
          else k
        have hpf_invol : Function.Involutive pfFun := fun k => by
          simp only [pfFun]
          by_cases h : k.1 < 2 * (n / 2)
          · by_cases hev : k.1 % 2 = 0
            · simp only [dite_eq_left h, dite_eq_left hev]
              have h1 : k.1 + 1 < 2 * (n / 2) := by omega
              have h2 : ¬ (k.1 + 1) % 2 = 0 := by omega
              simp only [dite_eq_left h1, dite_eq_right h2]
              exact Fin.ext (Nat.add_sub_cancel k.1 1)
            · simp only [dite_eq_left h, dite_eq_right hev]
              have h1 : k.1 - 1 < 2 * (n / 2) := by omega
              have h2 : (k.1 - 1) % 2 = 0 := by omega
              simp only [dite_eq_left h1, dite_eq_left h2]
              exact Fin.ext (by dsimp; omega)
          · simp [h]
        let pairFlip : Equiv.Perm (Fin n) :=
          Function.Involutive.toPerm pfFun hpf_invol
        have hpf_apply : ∀ k, pairFlip k = pfFun k := fun _ => rfl
        have hpf_inv : ∀ k, pairFlip (pairFlip k) = k := hpf_invol
        have hpf_fix : ∀ k, pairFlip k = k ↔ ¬ k.1 < 2 * (n / 2) := by
          intro k
          rw [hpf_apply]
          by_cases h : k.1 < 2 * (n / 2)
          · simp only [pfFun, dite_eq_left h, h, not_true_eq_false, iff_false]
            by_cases hev : k.1 % 2 = 0
            · simp only [dite_eq_left hev]; intro heq; have := congrArg Fin.val heq; dsimp at this
              omega
            · simp only [dite_eq_right hev]; intro heq; have := congrArg Fin.val heq; dsimp at this
              omega
          · simp [pfFun, h]
        let β : Equiv.Perm (Fin n) := π⁻¹ * pairFlip * π
        have hβ_inv : ∀ k, β (β k) = k := fun k => by simp [β, hpf_inv]
        have hα_uniq : ∀ x y, pairFlip x = x → pairFlip y = y → x = y := by
          intro x y hx hy
          rw [hpf_fix] at hx hy
          exact Fin.ext (by omega)
        have hβ_uniq : ∀ x y, β x = x → β y = y → x = y := by
          intro x y hx hy
          have hx' : pairFlip (π x) = π x := by have := congrArg π hx; simpa [β] using this
          have hy' : pairFlip (π y) = π y := by have := congrArg π hy; simpa [β] using this
          exact π.injective (hα_uniq _ _ hx' hy')
        obtain ⟨color, hcolα, hcolβ, hcolFix⟩ :=
          exists_involution_two_coloring pairFlip β hpf_inv hβ_inv hα_uniq hβ_uniq
        let inFlip : Fin (n / 2) → Bool := fun i => color ⟨2 * i.1, by omega⟩
        let outFlip : Fin (n / 2) → Bool := fun j => color (π⁻¹ ⟨2 * j.1, by omega⟩)
        let inSw : Fin (n / 2) → R × R := fun i => if inFlip i then (1, -1) else (0, 0)
        let outSw : Fin (n / 2) → R × R := fun j => if outFlip j then (1, -1) else (0, 0)
        let permOfFlip : (Fin (n / 2) → Bool) → Equiv.Perm (Fin n) := fun fl =>
          let f : Fin n → Fin n := fun k =>
            if h : k.1 < 2 * (n / 2) then if fl ⟨k.1 / 2, by omega⟩ then pairFlip k else k else k
          have hf_inv : Function.Involutive f := fun k => by
            simp only [f]
            by_cases h : k.1 < 2 * (n / 2)
            · simp only [dite_eq_left h]
              by_cases hf : fl ⟨k.1 / 2, by omega⟩
              · simp only [ite_eq_left hf]
                have hlt' : (pairFlip k).1 < 2 * (n / 2) := by
                  rw [hpf_apply]; by_cases hev : k.1 % 2 = 0 <;> simp [pfFun, h, hev] <;> omega
                have hdiv : (pairFlip k).1 / 2 = k.1 / 2 := by
                  rw [hpf_apply]; by_cases hev : k.1 % 2 = 0 <;> simp [pfFun, h, hev] <;> omega
                have hidx : (⟨(pairFlip k).1 / 2, by omega⟩ : Fin (n / 2)) =
                    ⟨k.1 / 2, by omega⟩ := Fin.ext hdiv
                simp only [dite_eq_left hlt', hidx, ite_eq_left hf, hpf_inv]
              · simp [h, hf]
            · simp [h]
          Function.Involutive.toPerm f hf_inv
        have hpermOfFlip_apply : ∀ fl k, permOfFlip fl k =
            if h : k.1 < 2 * (n / 2) then if fl ⟨k.1 / 2, by omega⟩ then pairFlip k else k else k :=
          fun _ _ => rfl
        let πIn := permOfFlip inFlip
        let πOut := permOfFlip outFlip
        have hpair_eq_signed : ∀ (fl : Fin (n / 2) → Bool),
            ∃ σ : Fin n → Bool,
              pairLayer n (fun i => if fl i then ((1 : R), -1) else (0, 0)) =
                signedPermMatrix (permOfFlip fl) σ := by
          intro fl
          refine ⟨fun c =>
            if h : c.1 < 2 * (n / 2) then
              if fl ⟨c.1 / 2, by omega⟩ then decide (c.1 % 2 = 1) else true
            else true, ?_⟩
          ext r c
          rw [pairLayer_apply]
          simp only [signedPermMatrix, Matrix.of_apply, hpermOfFlip_apply]
          by_cases hc : c.1 < 2 * (n / 2)
          · simp only [dite_eq_left hc]
            by_cases hfl : fl ⟨c.1 / 2, by omega⟩
            · simp only [ite_eq_left hfl]
              have hpfc_lt : (pairFlip c).1 < 2 * (n / 2) := by
                rw [hpf_apply]; by_cases hev : c.1 % 2 = 0 <;> simp [pfFun, hc, hev] <;> omega
              by_cases hr : r.1 < 2 * (n / 2)
              · simp only [dite_eq_left hr]
                by_cases hdiv : r.1 / 2 = c.1 / 2
                · have hidx : (⟨r.1 / 2, by omega⟩ : Fin (n / 2)) = ⟨c.1 / 2, by omega⟩ :=
                    Fin.ext hdiv
                  simp only [ite_eq_left hdiv, hidx, ite_eq_left hfl, shear2_swap, Matrix.of_apply]
                  have hr01 : r.1 % 2 = 0 ∨ r.1 % 2 = 1 := by omega
                  have hc01 : c.1 % 2 = 0 ∨ c.1 % 2 = 1 := by omega
                  rcases hr01 with hr0 | hr1 <;> rcases hc01 with hc0 | hc1
                  · have hne : r ≠ pairFlip c := by
                      intro h; have := congrArg Fin.val h
                      rw [hpf_apply] at this
                      simp only [pfFun, dite_eq_left hc, dite_eq_left hc0] at this
                      omega
                    have hr' : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hr0
                    have hc' : (⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hc0
                    simp [hr', hc', hne]
                  · have heq : r = pairFlip c := Fin.ext (by
                      rw [hpf_apply]
                      simp only [pfFun, dite_eq_left hc, dite_eq_right (by omega : ¬ c.1 % 2 = 0)]
                      omega)
                    have hr' : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hr0
                    have hc' : (⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hc1
                    rw [hr', hc', ite_eq_left heq]
                    simp [hc, hc1]
                  · have heq : r = pairFlip c := Fin.ext (by
                      rw [hpf_apply]; simp only [pfFun, dite_eq_left hc, dite_eq_left hc0]; omega)
                    have hr' : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hr1
                    have hc' : (⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hc0
                    rw [hr', hc', ite_eq_left heq]
                    simp [hc, hc0]
                  · have hne : r ≠ pairFlip c := by
                      intro h; have := congrArg Fin.val h
                      rw [hpf_apply] at this
                      simp only [pfFun, dite_eq_left hc, dite_eq_right (by omega : ¬ c.1 % 2 = 0)]
                        at this
                      omega
                    have hr' : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hr1
                    have hc' : (⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := Fin.ext hc1
                    simp [hr', hc', hne]
                · have hne : r ≠ pairFlip c := by
                    intro h; apply hdiv
                    have := congrArg Fin.val h; rw [hpf_apply] at this
                    by_cases hev : c.1 % 2 = 0 <;> simp [pfFun, hc, hev] at this <;> omega
                  simp [hdiv, hne]
              · have hne : r ≠ pairFlip c := fun h => hr (h ▸ hpfc_lt)
                have hrc : r ≠ c := fun h => hr (h ▸ hc)
                simp [hr, hne, hrc]
            · simp only [ite_eq_right hfl, ↓reduceIte]
              by_cases hr : r.1 < 2 * (n / 2)
              · simp only [dite_eq_left hr]
                by_cases hdiv : r.1 / 2 = c.1 / 2
                · have hidx : (⟨r.1 / 2, by omega⟩ : Fin (n / 2)) = ⟨c.1 / 2, by omega⟩ :=
                    Fin.ext hdiv
                  simp only [ite_eq_left hdiv, hidx, ite_eq_right hfl, shear2_zero,
                    Matrix.one_apply]
                  by_cases hrc : r = c
                  · subst hrc; simp [hc]
                  · have hne : (⟨r.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) ≠
                        ⟨c.1 % 2, Nat.mod_lt _ (by decide)⟩ := by
                      intro h; apply hrc
                      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                    simp [hrc, hne]
                · have hne : r ≠ c := fun h => hdiv (congrArg (fun x : Fin n => x.1 / 2) h)
                  simp [hdiv, hne]
              · have hne : r ≠ c := fun h => hr (h ▸ hc)
                simp [hr, hne]
          · simp only [dite_eq_right hc, ↓reduceIte]
            by_cases hr : r.1 < 2 * (n / 2)
            · have hne : r ≠ c := fun h => hc (h ▸ hr)
              simp [hr, hc, hne]
            · simp [hr]
        let πMid : Equiv.Perm (Fin n) := πOut⁻¹ * π * πIn⁻¹
        have hmid_preserves : ∀ k : Fin n,
            (benesSplitEquiv n k).isLeft ↔ (benesSplitEquiv n (πMid k)).isLeft := by
          have hisLeft : ∀ x : Fin n,
              (benesSplitEquiv n x).isLeft = true ↔ x.1 < 2 * (n / 2) ∧ x.1 % 2 = 0 :=
            benesSplitEquiv_isLeft_iff n
          have hin_color : ∀ x : Fin n,
              (benesSplitEquiv n (πIn x)).isLeft = true ↔ color x = false := by
            intro x
            rw [hisLeft]
            by_cases h : x.1 < 2 * (n / 2)
            · have hne : pairFlip x ≠ x := fun hf => (hpf_fix x).mp hf h
              have hflip_col := hcolα x hne
              by_cases hev : x.1 % 2 = 0
              · have h2i : (⟨2 * (x.1 / 2), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
                have hfl : inFlip ⟨x.1 / 2, by omega⟩ = color x := by simp [inFlip, h2i]
                simp only [πIn, hpermOfFlip_apply, dite_eq_left h, hfl]
                cases hcx : color x
                · simp [h, hev]
                · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
                  intro ⟨_, hmod⟩
                  rw [hpf_apply] at hmod
                  simp only [pfFun, dite_eq_left h, dite_eq_left hev] at hmod
                  omega
              · have h2i : (⟨2 * (x.1 / 2), by omega⟩ : Fin n) = pairFlip x := Fin.ext (by
                  rw [hpf_apply]; simp only [pfFun, dite_eq_left h, dite_eq_right hev]; omega)
                have hfl : inFlip ⟨x.1 / 2, by omega⟩ = !color x := by
                  simp [inFlip, h2i, hflip_col]
                simp only [πIn, hpermOfFlip_apply, dite_eq_left h, hfl]
                cases hcx : color x
                · simp only [Bool.not_false, ↓reduceIte, iff_true]
                  rw [hpf_apply]; simp only [pfFun, dite_eq_left h, dite_eq_right hev]; omega
                · simp [hev]
            · have hfix : pairFlip x = x := (hpf_fix x).mpr h
              have hcolT : color x = true := hcolFix x (Or.inl hfix)
              simp [πIn, hpermOfFlip_apply, h, hcolT]
          have hout_color : ∀ y : Fin n,
              (benesSplitEquiv n (πOut⁻¹ y)).isLeft = true ↔ color (π⁻¹ y) = false := by
            intro y
            have hinv : πOut⁻¹ = πOut := by
              apply inv_eq_iff_mul_eq_one.mpr
              ext z; exact congrArg Fin.val ((permOfFlip outFlip).left_inv z)
            rw [hinv, hisLeft]
            by_cases h : y.1 < 2 * (n / 2)
            · have hne_pf : pairFlip y ≠ y := fun hf => (hpf_fix y).mp hf h
              have hne_β : β (π⁻¹ y) ≠ π⁻¹ y := by
                intro hfix; apply hne_pf
                have := congrArg π hfix; simpa [β] using this
              have hcol_pair : color (π⁻¹ (pairFlip y)) = !color (π⁻¹ y) := by
                have h1 : β (π⁻¹ y) = π⁻¹ (pairFlip y) := by simp [β]
                rw [← h1]; exact hcolβ (π⁻¹ y) hne_β
              by_cases hev : y.1 % 2 = 0
              · have h2j : (⟨2 * (y.1 / 2), by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
                have hfl : outFlip ⟨y.1 / 2, by omega⟩ = color (π⁻¹ y) := by simp [outFlip, h2j]
                simp only [πOut, hpermOfFlip_apply, dite_eq_left h, hfl]
                cases hcy : color (π⁻¹ y)
                · simp [h, hev]
                · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
                  intro ⟨_, hmod⟩
                  rw [hpf_apply] at hmod
                  simp only [pfFun, dite_eq_left h, dite_eq_left hev] at hmod
                  omega
              · have h2j : (⟨2 * (y.1 / 2), by omega⟩ : Fin n) = pairFlip y := Fin.ext (by
                  rw [hpf_apply]; simp only [pfFun, dite_eq_left h, dite_eq_right hev]; omega)
                have hfl : outFlip ⟨y.1 / 2, by omega⟩ = !color (π⁻¹ y) := by
                  simp only [outFlip, h2j]; exact hcol_pair
                simp only [πOut, hpermOfFlip_apply, dite_eq_left h, hfl]
                cases hcy : color (π⁻¹ y)
                · simp only [Bool.not_false, ↓reduceIte, iff_true]
                  rw [hpf_apply]; simp only [pfFun, dite_eq_left h, dite_eq_right hev]; omega
                · simp [hev]
            · have hfix_pf : pairFlip y = y := (hpf_fix y).mpr h
              have hfix_β : β (π⁻¹ y) = π⁻¹ y := by simp [β, hfix_pf]
              have hcolT : color (π⁻¹ y) = true := hcolFix (π⁻¹ y) (Or.inr hfix_β)
              have hπy : πOut y = y := by simp [πOut, hpermOfFlip_apply, h]
              rw [hπy, hcolT]
              simp [h]
          intro k
          have h1 := hin_color (πIn⁻¹ k)
          have h1a : πIn (πIn⁻¹ k) = k := Equiv.apply_symm_apply πIn k
          rw [h1a] at h1
          have h2 := hout_color (π (πIn⁻¹ k))
          have h2a : π⁻¹ (π (πIn⁻¹ k)) = πIn⁻¹ k := Equiv.symm_apply_apply π _
          rw [h2a] at h2
          simp only [πMid, Equiv.Perm.mul_apply]
          exact h1.trans h2.symm
        let πSum : Equiv.Perm (Fin (n / 2) ⊕ Fin (n - n / 2)) :=
          (benesSplitEquiv n).symm.trans (πMid.trans (benesSplitEquiv n))
        have hsum_left : ∀ i : Fin (n / 2), (πSum (Sum.inl i)).isLeft = true := by
          intro i
          have h := hmid_preserves ((benesSplitEquiv n).symm (Sum.inl i))
          simp only [Equiv.apply_symm_apply, Sum.isLeft_inl] at h
          exact h.mp trivial
        have hsum_right : ∀ j : Fin (n - n / 2), (πSum (Sum.inr j)).isRight = true := by
          intro j
          have h := hmid_preserves ((benesSplitEquiv n).symm (Sum.inr j))
          simp only [Equiv.apply_symm_apply, Sum.isLeft_inr] at h
          change false = true ↔ (πSum (Sum.inr j)).isLeft = true at h
          cases hx : πSum (Sum.inr j) with
          | inl a => rw [hx, Sum.isLeft_inl] at h; exact (Bool.false_ne_true (h.mpr rfl)).elim
          | inr b => rfl
        have hsum_inv_left : ∀ i : Fin (n / 2), (πSum.symm (Sum.inl i)).isLeft = true := by
          intro i
          cases h : πSum.symm (Sum.inl i) with
          | inl a => rfl
          | inr b =>
              have h1 := hsum_right b
              rw [← h, Equiv.apply_symm_apply] at h1; simp at h1
        have hsum_inv_right : ∀ j : Fin (n - n / 2), (πSum.symm (Sum.inr j)).isRight = true := by
          intro j
          cases h : πSum.symm (Sum.inr j) with
          | inl a =>
              have h1 := hsum_left a
              rw [← h, Equiv.apply_symm_apply] at h1; simp at h1
          | inr b => rfl
        let πT : Equiv.Perm (Fin (n / 2)) :=
          { toFun := fun i => (πSum (Sum.inl i)).getLeft (hsum_left i)
            invFun := fun i => (πSum.symm (Sum.inl i)).getLeft (hsum_inv_left i)
            left_inv := fun i => by
              have h1 : Sum.inl ((πSum (Sum.inl i)).getLeft (hsum_left i)) = πSum (Sum.inl i) :=
                Sum.inl_getLeft _ (hsum_left i)
              have h2 : Sum.inl ((πSum.symm (Sum.inl
                  ((πSum (Sum.inl i)).getLeft (hsum_left i)))).getLeft (hsum_inv_left _)) =
                  πSum.symm (Sum.inl ((πSum (Sum.inl i)).getLeft (hsum_left i))) :=
                Sum.inl_getLeft _ _
              exact Sum.inl.inj (h2.trans (by rw [h1, Equiv.symm_apply_apply]))
            right_inv := fun i => by
              have h1 : Sum.inl ((πSum.symm (Sum.inl i)).getLeft (hsum_inv_left i)) =
                  πSum.symm (Sum.inl i) := Sum.inl_getLeft _ (hsum_inv_left i)
              have h2 : Sum.inl ((πSum (Sum.inl
                  ((πSum.symm (Sum.inl i)).getLeft (hsum_inv_left i)))).getLeft (hsum_left _)) =
                  πSum (Sum.inl ((πSum.symm (Sum.inl i)).getLeft (hsum_inv_left i))) :=
                Sum.inl_getLeft _ _
              exact Sum.inl.inj (h2.trans (by rw [h1, Equiv.apply_symm_apply])) }
        let πB : Equiv.Perm (Fin (n - n / 2)) :=
          { toFun := fun j => (πSum (Sum.inr j)).getRight (hsum_right j)
            invFun := fun j => (πSum.symm (Sum.inr j)).getRight (hsum_inv_right j)
            left_inv := fun j => by
              have h1 : Sum.inr ((πSum (Sum.inr j)).getRight (hsum_right j)) =
                  πSum (Sum.inr j) := Sum.inr_getRight _ (hsum_right j)
              have h2 : Sum.inr ((πSum.symm (Sum.inr
                  ((πSum (Sum.inr j)).getRight (hsum_right j)))).getRight (hsum_inv_right _)) =
                  πSum.symm (Sum.inr ((πSum (Sum.inr j)).getRight (hsum_right j))) :=
                Sum.inr_getRight _ _
              exact Sum.inr.inj (h2.trans (by rw [h1, Equiv.symm_apply_apply]))
            right_inv := fun j => by
              have h1 : Sum.inr ((πSum.symm (Sum.inr j)).getRight (hsum_inv_right j)) =
                  πSum.symm (Sum.inr j) := Sum.inr_getRight _ (hsum_inv_right j)
              have h2 : Sum.inr ((πSum (Sum.inr
                  ((πSum.symm (Sum.inr j)).getRight (hsum_inv_right j)))).getRight
                  (hsum_right _)) =
                  πSum (Sum.inr ((πSum.symm (Sum.inr j)).getRight (hsum_inv_right j))) :=
                Sum.inr_getRight _ _
              exact Sum.inr.inj (h2.trans (by rw [h1, Equiv.apply_symm_apply])) }
        obtain ⟨θT, σT, hT⟩ := ih (n / 2) (by omega) πT
        obtain ⟨θB, σB, hB⟩ := ih (n - n / 2) (by omega) πB
        obtain ⟨σIn, hIn⟩ := hpair_eq_signed inFlip
        obtain ⟨σOut, hOut⟩ := hpair_eq_signed outFlip
        let σMid : Fin n → Bool := fun k =>
          Sum.elim σT σB (benesSplitEquiv n k)
        have hMid : splitLayer n (benesMat (n / 2) θT) (benesMat (n - n / 2) θB) =
            signedPermMatrix (R := R) πMid σMid := by
          rw [hT, hB]
          ext r c
          rw [splitLayer_apply]
          have hπMid_eq : r = πMid c ↔ benesSplitEquiv n r = πSum (benesSplitEquiv n c) := by
            simp only [πSum, Equiv.trans_apply, Equiv.symm_apply_apply]
            exact (benesSplitEquiv n).injective.eq_iff.symm
          obtain ⟨x, hx⟩ : ∃ x, benesSplitEquiv n c = x := ⟨_, rfl⟩
          obtain ⟨y, hy⟩ : ∃ y, benesSplitEquiv n r = y := ⟨_, rfl⟩
          have hσ : σMid c = Sum.elim σT σB x := by
            dsimp only [σMid]
            rw [hx]
          rw [hx, hy] at hπMid_eq ⊢
          rcases x with i | j
          · have hsum_eq : πSum (Sum.inl i) = Sum.inl (πT i) := (Sum.inl_getLeft _ _).symm
            rw [hsum_eq] at hπMid_eq
            rcases y with i' | j'
            · have hiff : r = πMid c ↔ i' = πT i := by simpa using hπMid_eq
              rw [Matrix.fromBlocks_apply₁₁]
              simp only [signedPermMatrix, Matrix.of_apply, hσ, Sum.elim_inl]
              by_cases hrc : r = πMid c
              · rw [ite_eq_left hrc, ite_eq_left (hiff.mp hrc)]
              · rw [ite_eq_right hrc, ite_eq_right (fun h => hrc (hiff.mpr h))]
            · have hne : r ≠ πMid c := fun h => by cases hπMid_eq.mp h
              rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
              simp only [signedPermMatrix, Matrix.of_apply, ite_eq_right hne]
          · have hsum_eq : πSum (Sum.inr j) = Sum.inr (πB j) := (Sum.inr_getRight _ _).symm
            rw [hsum_eq] at hπMid_eq
            rcases y with i' | j'
            · have hne : r ≠ πMid c := fun h => by cases hπMid_eq.mp h
              rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
              simp only [signedPermMatrix, Matrix.of_apply, ite_eq_right hne]
            · have hiff : r = πMid c ↔ j' = πB j := by simpa using hπMid_eq
              rw [Matrix.fromBlocks_apply₂₂]
              simp only [signedPermMatrix, Matrix.of_apply, hσ, Sum.elim_inr]
              by_cases hrc : r = πMid c
              · rw [ite_eq_left hrc, ite_eq_left (hiff.mp hrc)]
              · rw [ite_eq_right hrc, ite_eq_right (fun h => hrc (hiff.mpr h))]
        refine ⟨packParams hn inSw θT θB outSw,
          fun j => !(!σOut (πMid (πIn j)) != σMid (πIn j)) != σIn j, ?_⟩
        rw [benesMat_ge3 hn, sliceInSw_pack, sliceTop_pack, sliceBot_pack, sliceOutSw_pack,
          hMid, hIn, hOut, signedPermMatrix_mul, signedPermMatrix_mul]
        have hperm : πOut * πMid * πIn = π := by simp [πMid, mul_assoc]
        rw [hperm]

/-! ### Nonsingular submatrix extraction and Schwartz–Zippel bounds (Lemma 5.1) -/

/-- Extract a nonsingular `r × r` submatrix from any matrix `M ∈ F^{n × n}` of rank at least `r`. -/
theorem exists_nonsingular_submatrix_of_le_rank {F : Type*} [Field F] {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (hr : r ≤ M.rank) :
    ∃ (rows cols : Fin r ↪ Fin n), (M.submatrix rows cols).det ≠ 0 := by
  have hcol_span : Submodule.span F (Set.range (fun j : Fin n => fun i : Fin n => M i j)) =
      LinearMap.range M.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
        (fun x y _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Matrix.mulVec_add, ha, hb]⟩)
        (fun c x _ ⟨a, ha⟩ => ⟨c • a, by rw [Matrix.mulVec_smul, ha]⟩) hv
      rcases hy with ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro ⟨x, rfl⟩
      have hx : M.mulVec x = ∑ j : Fin n, x j • (fun i => M i j) := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  classical
  have hfin_col : ∃ cols : Fin r ↪ Fin n,
      LinearIndependent F (fun j : Fin r => fun i => M i (cols j)) := by
    obtain ⟨I, a, ha_inj, hsp, hli⟩ :=
      exists_linearIndependent' F (fun j : Fin n => fun i : Fin n => M i j)
    have hfinI : Finite I := Finite.of_injective a ha_inj
    let _ : Fintype I := Fintype.ofFinite I
    have hsp' : Submodule.span F (Set.range (fun j : I => fun i : Fin n => M i (a j))) =
        LinearMap.range M.mulVecLin := by
      rw [← hcol_span]; exact hsp
    have hcard_I : Fintype.card I = M.rank := by
      have hb : Module.Basis I F (LinearMap.range M.mulVecLin) :=
        Module.Basis.mk (v := fun j : I => ⟨fun i => M i (a j), by
          rw [← hcol_span]; exact Submodule.subset_span ⟨a j, rfl⟩⟩)
          (by
            rw [Fintype.linearIndependent_iff] at hli ⊢
            intro g hg; apply hli g
            have := congrArg Subtype.val hg; simpa using this)
          (by
            intro ⟨v, hv⟩ _
            rw [← hsp'] at hv
            rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv ⊢
            obtain ⟨c, hc⟩ := hv
            refine ⟨c, Subtype.ext ?_⟩
            simpa [Finsupp.sum, Submodule.coe_sum] using hc)
      have hfr := Module.finrank_eq_card_basis hb
      simpa [Matrix.rank] using hfr.symm
    let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let cols : Fin r ↪ Fin n :=
      ⟨fun k => a (eI ⟨k.1, by omega⟩), fun u v huv => by
        have h2 := eI.injective (ha_inj huv)
        exact Fin.ext (by simpa using congrArg Fin.val h2)⟩
    refine ⟨cols, ?_⟩
    exact hli.comp (fun k : Fin r => eI ⟨k.1, by omega⟩) (fun u v huv => by
      have h2 := eI.injective huv
      exact Fin.ext (by simpa using congrArg Fin.val h2))
  obtain ⟨cols, hli_cols⟩ := hfin_col
  let C : Matrix (Fin n) (Fin r) F := M.submatrix id cols
  have hrank_C : C.rank = r := by
    have hinj : Function.Injective C.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hsum : ∑ j : Fin r, v j • (fun i : Fin n => M i (cols j)) = 0 := by
        ext i; have := congrFun hv i; simpa [C, Matrix.mulVec, dotProduct, mul_comm] using this
      rw [Fintype.linearIndependent_iff] at hli_cols
      exact funext (hli_cols v hsum)
    have hfr := LinearMap.finrank_range_of_inj hinj
    simpa [Matrix.rank, Module.finrank_fin_fun] using hfr
  have hrank_CT : Cᵀ.rank = r := by rw [Matrix.rank_transpose, hrank_C]
  have hrow_span : Submodule.span F (Set.range (fun i : Fin n => fun j : Fin r => Cᵀ j i)) =
      LinearMap.range Cᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · intro hv
      refine Submodule.span_induction (fun y hy => ?_) ⟨0, by simp⟩
        (fun x y _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Matrix.mulVec_add, ha, hb]⟩)
        (fun c x _ ⟨a, ha⟩ => ⟨c • a, by rw [Matrix.mulVec_smul, ha]⟩) hv
      rcases hy with ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro ⟨x, rfl⟩
      have hx : Cᵀ.mulVec x = ∑ i : Fin n, x i • (fun j => Cᵀ j i) := by
        ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨J, b, hb_inj, hsp_J, hli_J⟩ :=
    exists_linearIndependent' F (fun i : Fin n => fun j : Fin r => Cᵀ j i)
  have hfinJ : Finite J := Finite.of_injective b hb_inj
  let _ : Fintype J := Fintype.ofFinite J
  have hsp_J' : Submodule.span F (Set.range (fun i : J => fun j : Fin r => Cᵀ j (b i))) =
      LinearMap.range Cᵀ.mulVecLin := by
    rw [← hrow_span]; exact hsp_J
  have hcard_J : Fintype.card J = r := by
    have hb : Module.Basis J F (LinearMap.range Cᵀ.mulVecLin) :=
      Module.Basis.mk (v := fun i : J => ⟨fun j => Cᵀ j (b i), by
        rw [← hrow_span]; exact Submodule.subset_span ⟨b i, rfl⟩⟩)
        (by
          rw [Fintype.linearIndependent_iff] at hli_J ⊢
          intro g hg; apply hli_J g
          have := congrArg Subtype.val hg; simpa using this)
        (by
          intro ⟨v, hv⟩ _
          rw [← hsp_J'] at hv
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv ⊢
          obtain ⟨c, hc⟩ := hv
          refine ⟨c, Subtype.ext ?_⟩
          simpa [Finsupp.sum, Submodule.coe_sum] using hc)
    have hfr := Module.finrank_eq_card_basis hb
    rw [← hrank_CT]
    simpa [Matrix.rank] using hfr.symm
  let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq hcard_J).symm
  let rows : Fin r ↪ Fin n :=
    ⟨fun k => b (eJ k), fun u v huv => eJ.injective (hb_inj huv)⟩
  refine ⟨rows, cols, ?_⟩
  have hli_sub : LinearIndependent F (fun k : Fin r => fun j : Fin r => M (rows k) (cols j)) :=
    hli_J.comp eJ eJ.injective
  have hdet_T : (M.submatrix rows cols)ᵀ.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv0
    rw [Fintype.linearIndependent_iff] at hli_sub
    apply funext
    apply hli_sub v
    ext j
    have := congrFun hmv j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  rwa [Matrix.det_transpose] at hdet_T

private theorem exists_perm_extending_emb {n r : ℕ} (hr : r ≤ n) (e : Fin r ↪ Fin n) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin r, π ⟨i.1, by omega⟩ = e i := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.image fun i : Fin r => (⟨i.1, by omega⟩ : Fin n)
  let S₂ : Finset (Fin n) := Finset.univ.image e
  have hcard1 : S₁.card = r := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard2 : S₂.card = r := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : (S₁ᶜ : Finset (Fin n)).card = (S₂ᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard1, hcard2]
  let eCompl : {x : Fin n // x ∉ S₁} ≃ {y : Fin n // y ∉ S₂} :=
    Fintype.equivOfCardEq (by
      have hc1 : Fintype.card {x : Fin n // x ∉ S₁} = S₁ᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe S₁ᶜ
      have hc2 : Fintype.card {y : Fin n // y ∉ S₂} = S₂ᶜ.card := by
        simpa [Finset.mem_compl] using Fintype.card_coe S₂ᶜ
      rw [hc1, hc2, hcard_compl])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun x =>
        if h : x.1 < r then e ⟨x.1, h⟩
        else (eCompl ⟨x, fun hx => by
          rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
          have := congrArg Fin.val hi; dsimp at this; omega⟩).1
      invFun := fun y =>
        if h : y ∈ S₂ then
          ⟨(Finset.mem_image.mp h).choose.1, by omega⟩
        else (eCompl.symm ⟨y, h⟩).1
      left_inv := fun x => by
        by_cases h : x.1 < r
        · have hmem : e ⟨x.1, h⟩ ∈ S₂ := Finset.mem_image.mpr ⟨⟨x.1, h⟩, Finset.mem_univ _, rfl⟩
          simp only [dite_eq_left h, dite_eq_left hmem]
          have heq := e.injective (Finset.mem_image.mp hmem).choose_spec.2
          exact Fin.ext (by simp)
        · have hnot : x ∉ S₁ := fun hx => by
            rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
            have := congrArg Fin.val hi; dsimp at this; omega
          have hnot2 : (eCompl ⟨x, hnot⟩).1 ∉ S₂ := (eCompl ⟨x, hnot⟩).2
          simp only [dite_eq_right h, dite_eq_right hnot2]
          exact congrArg Subtype.val (eCompl.symm_apply_apply ⟨x, hnot⟩)
      right_inv := fun y => by
        by_cases h : y ∈ S₂
        · simp only [dite_eq_left h]
          have hlt : (Finset.mem_image.mp h).choose.1 < r := (Finset.mem_image.mp h).choose.2
          simp only [dite_eq_left hlt]
          exact (Finset.mem_image.mp h).choose_spec.2
        · simp only [dite_eq_right h]
          have hnot : (eCompl.symm ⟨y, h⟩).1 ∉ S₁ := (eCompl.symm ⟨y, h⟩).2
          have hge : ¬ (eCompl.symm ⟨y, h⟩).1.1 < r := fun hlt =>
            hnot (Finset.mem_image.mpr ⟨⟨(eCompl.symm ⟨y, h⟩).1.1, hlt⟩, Finset.mem_univ _, rfl⟩)
          simp only [dite_eq_right hge]
          exact congrArg Subtype.val (eCompl.apply_symm_apply ⟨y, h⟩) }
  exact ⟨π, fun i => by simp [π, i.2]⟩

/-- Leading `r × r` submatrix of an `n × n` matrix `M` (for `r ≤ n`). -/
def leadingBlock {R : Type*} {n : ℕ} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin r) (Fin r) R :=
  M.submatrix (fun i => ⟨i.1, by omega⟩) (fun j => ⟨j.1, by omega⟩)

@[simp]
theorem leadingBlock_apply {R : Type*} {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin r) :
    leadingBlock r hr M i j = M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  simp [leadingBlock]

@[simp]
theorem leadingBlock_map {R S : Type*} {n : ℕ} (r : ℕ) (hr : r ≤ n)
    (f : R → S) (M : Matrix (Fin n) (Fin n) R) :
    (leadingBlock r hr M).map f = leadingBlock r hr (M.map f) := by
  ext i j; simp [leadingBlock]

/-- Rank of an `n × n` matrix is at most `n`. -/
theorem rank_le_dim {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M.rank ≤ n := by
  have := Submodule.finrank_le (LinearMap.range M.mulVecLin)
  simpa [Matrix.rank, Module.finrank_fin_fun] using this

/-- **PRECONDSXS probability bound for Beneš preconditioners**: for any matrix `M ∈ F^{n × n}` over
a finite field `F` and any `r ≤ M.rank`, sampling uniform independent Beneš parameter pairs
`(θ₁, θ₂)` makes the leading `r × r` block of `benesMat n θ₁ * M * benesMat n θ₂` nonsingular with
failure probability at most `12 * r * Nat.clog 2 n / |F|`. -/
theorem precondsxs_benes_failProb_le {F : Type} [Field F] [Fintype F]
    {n r : ℕ} (M : Matrix (Fin n) (Fin n) F) (hr : r ≤ M.rank) :
    failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
        (leadingBlock r (hr.trans (rank_le_dim M)) (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0) ≤
      (12 * r * Nat.clog 2 n : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hrn : r ≤ n := hr.trans (rank_le_dim M)
  let k := benesParamCount n
  let X₁ : Fin k → MvPolynomial (Fin (k + k)) F := fun i => MvPolynomial.X (Fin.castAdd k i)
  let X₂ : Fin k → MvPolynomial (Fin (k + k)) F := fun i => MvPolynomial.X (Fin.natAdd k i)
  let Mpoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (k + k)) F) :=
    benesMat n X₁ * M.map MvPolynomial.C * benesMat n X₂
  let P : MvPolynomial (Fin (k + k)) F := (leadingBlock r hrn Mpoly).det
  have heval : ∀ (θ₁ θ₂ : Fin k → F),
      MvPolynomial.eval (Fin.append θ₁ θ₂) P =
        (leadingBlock r hrn (benesMat n θ₁ * M * benesMat n θ₂)).det := by
    intro θ₁ θ₂
    simp only [P, RingHom.map_det]
    congr 1
    ext i j
    simp only [leadingBlock, Matrix.submatrix_apply]
    have hmap : Mpoly.map (MvPolynomial.eval (Fin.append θ₁ θ₂)) =
        benesMat n θ₁ * M * benesMat n θ₂ := by
      simp only [Mpoly, Matrix.map_mul, benesMat_map]
      congr 1
      · congr 1
        · congr 1; funext t; simp only [Function.comp_apply, X₁, MvPolynomial.eval_X]
          exact Fin.append_left θ₁ θ₂ t
        · ext u v; simp
      · congr 1; funext t; simp only [Function.comp_apply, X₂, MvPolynomial.eval_X]
        exact Fin.append_right θ₁ θ₂ t
    exact congrFun (congrFun hmap ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  have hP_ne : P ≠ 0 := by
    obtain ⟨rows, cols, hdet⟩ := exists_nonsingular_submatrix_of_le_rank M hr
    obtain ⟨πR, hπR⟩ := exists_perm_extending_emb hrn rows
    obtain ⟨πC, hπC⟩ := exists_perm_extending_emb hrn cols
    obtain ⟨θ₁, σ₁, hB₁⟩ := exists_benes_signed_perm (R := F) n πR⁻¹
    obtain ⟨θ₂, σ₂, hB₂⟩ := exists_benes_signed_perm (R := F) n πC
    intro hP0
    have hz : (leadingBlock r hrn (benesMat n θ₁ * M * benesMat n θ₂)).det = 0 := by
      rw [← heval θ₁ θ₂, hP0, map_zero]
    have hblk : leadingBlock r hrn (benesMat n θ₁ * M * benesMat n θ₂) =
        Matrix.diagonal (fun i : Fin r => if σ₁ (rows i) then (1 : F) else -1) *
          M.submatrix rows cols *
          Matrix.diagonal (fun j : Fin r => if σ₂ ⟨j.1, by omega⟩ then (1 : F) else -1) := by
      rw [hB₁, hB₂]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [leadingBlock, Matrix.submatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (cols j)]
      · rw [Finset.sum_eq_single (rows i)]
        · have h1 : (⟨i.1, by omega⟩ : Fin n) = πR⁻¹ (rows i) := by
            rw [← hπR i]; exact (Equiv.symm_apply_apply πR _).symm
          have h2 : cols j = πC ⟨j.1, by omega⟩ := (hπC j).symm
          simp only [signedPermMatrix, Matrix.of_apply, ite_eq_left h1, ite_eq_left h2]
        · intro u _ hu
          have hne : (⟨i.1, by omega⟩ : Fin n) ≠ πR⁻¹ u := by
            intro h; apply hu; rw [← hπR i, h]; exact (Equiv.apply_symm_apply πR u).symm
          simp only [signedPermMatrix, Matrix.of_apply, ite_eq_right hne, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hv
        have hne : v ≠ πC ⟨j.1, by omega⟩ := by rwa [hπC j]
        simp only [signedPermMatrix, Matrix.of_apply, ite_eq_right hne, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hblk, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hz
    have hprod1 : (∏ i : Fin r, (if σ₁ (rows i) then (1 : F) else -1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by cases σ₁ (rows i) <;> simp
    have hprod2 : (∏ j : Fin r, (if σ₂ ⟨j.1, by omega⟩ then (1 : F) else -1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by cases σ₂ ⟨j.1, by omega⟩ <;> simp
    exact hdet ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hprod2)).resolve_left hprod1)
  have hdeg : P.totalDegree ≤ 12 * r * Nat.clog 2 n := by
    have hdeg_B1 : ∀ u v : Fin n, (benesMat n X₁ u v).totalDegree ≤ 6 * Nat.clog 2 n := by
      intro u v
      have hren : benesMat n X₁ =
          (benesMat n (MvPolynomial.X : Fin k → MvPolynomial (Fin k) F)).map
            (MvPolynomial.rename (Fin.castAdd k)).toRingHom := by
        rw [benesMat_map]; congr 1; funext t; simp [X₁]
      rw [hren, Matrix.map_apply]
      exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_benesMat_le n u v)
    have hdeg_B2 : ∀ u v : Fin n, (benesMat n X₂ u v).totalDegree ≤ 6 * Nat.clog 2 n := by
      intro u v
      have hren : benesMat n X₂ =
          (benesMat n (MvPolynomial.X : Fin k → MvPolynomial (Fin k) F)).map
            (MvPolynomial.rename (Fin.natAdd k)).toRingHom := by
        rw [benesMat_map]; congr 1; funext t; simp [X₂]
      rw [hren, Matrix.map_apply]
      exact (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_benesMat_le n u v)
    have hdeg_M : ∀ u v : Fin n, (Mpoly u v).totalDegree ≤ 12 * Nat.clog 2 n := by
      intro u v
      let A1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (k + k)) F) :=
        benesMat n X₁ * M.map MvPolynomial.C
      have h1 : ∀ a b : Fin n, (A1 a b).totalDegree ≤ 6 * Nat.clog 2 n := by
        intro a b
        have hmul_eq : A1 a b = ∑ w : Fin n, benesMat n X₁ a w * (M.map MvPolynomial.C) w b :=
          Matrix.mul_apply (M := benesMat n X₁) (N := M.map MvPolynomial.C)
        rw [hmul_eq]
        refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          simp only [Matrix.map_apply, MvPolynomial.totalDegree_C, add_zero]
          exact hdeg_B1 a w)
      have hmul_eq2 : Mpoly u v = ∑ w : Fin n, A1 u w * benesMat n X₂ w v :=
        Matrix.mul_apply (M := A1) (N := benesMat n X₂)
      rw [hmul_eq2]
      refine MvPolynomial.totalDegree_finsetSum_le fun w _ => ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        have := add_le_add (h1 u w) (hdeg_B2 w v); omega)
    have hdet_deg := MvPolynomial.totalDegree_det_le (leadingBlock r hrn Mpoly)
      (12 * Nat.clog 2 n) (fun i j => hdeg_M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    simpa [P, Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm] using hdet_deg
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hP_ne hdeg
  let eApp : ((Fin k → F) × (Fin k → F)) ≃ (Fin (k + k) → F) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun v => (fun i => v (Fin.castAdd k i), fun j => v (Fin.natAdd k j))
      left_inv := fun ⟨a, b⟩ => by
        apply Prod.ext
        · funext i; exact Fin.append_left a b i
        · funext j; exact Fin.append_right a b j
      right_inv := fun v => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · exact Fin.append_left _ _ a
        · exact Fin.append_right _ _ b }
  have hcard_eq : (Finset.univ.filter fun θ : (Fin k → F) × (Fin k → F) =>
      ¬ (leadingBlock r hrn (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0).card =
      (Finset.univ.filter fun x : Fin (k + k) → F => MvPolynomial.eval x P = 0).card := by
    refine Finset.card_bij (fun θ _ => eApp θ) ?_ ?_ ?_
    · intro θ hθ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hθ ⊢
      simpa [eApp, heval] using hθ
    · intro a _ b _ hab; exact eApp.injective hab
    · intro x hx
      refine ⟨eApp.symm x, ?_, eApp.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx ⊢
      have h1 := heval (eApp.symm x).1 (eApp.symm x).2
      have h2 : Fin.append (eApp.symm x).1 (eApp.symm x).2 = x := eApp.apply_symm_apply x
      rw [h2, hx] at h1
      exact h1.symm
  have htot : Fintype.card ((Fin k → F) × (Fin k → F)) = Fintype.card F ^ (k + k) := by
    rw [Fintype.card_congr eApp, Fintype.card_fun, Fintype.card_fin]
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have htot_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (k + k) := pow_pos hqpos _
  rw [failProb_eq_card_div, hcard_eq, htot]
  push_cast
  rw [div_le_div_iff₀ htot_pos hqpos]
  exact_mod_cast hsz

/-- Simultaneous generic rank-profile bound: with failure probability at most
`6 * a * (a + 1) * Nat.clog 2 n / |F|`, every leading `r × r` minor (`1 ≤ r ≤ a`) of
`benesMat n θ₁ * M * benesMat n θ₂` is nonzero simultaneously. -/
theorem generic_rank_profile_benes_failProb_le {F : Type} [Field F] [Fintype F]
    {n a : ℕ} (M : Matrix (Fin n) (Fin n) F) (ha : a ≤ M.rank) :
    failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
        ∀ (r : ℕ) (hr : r ≤ a),
          (leadingBlock r (hr.trans (ha.trans (rank_le_dim M)))
            (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0) ≤
      (6 * a * (a + 1) * Nat.clog 2 n : ℝ) / (Fintype.card F : ℝ) := by
  have han : a ≤ n := ha.trans (rank_le_dim M)
  have hmono : failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
      ∀ (r : ℕ) (hr : r ≤ a),
        (leadingBlock r (hr.trans han) (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0) ≤
      failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
        ∀ r ∈ (Finset.univ : Finset (Fin a)),
          (leadingBlock (r.1 + 1) (by omega)
            (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0) := by
    apply failProb_mono
    intro θ hall r hr
    cases r with
    | zero => simp [leadingBlock]
    | succ r' => exact hall ⟨r', by omega⟩ (Finset.mem_univ _)
  refine hmono.trans ((failProb_forall_le Finset.univ _).trans ?_)
  have heach : ∀ r : Fin a,
      failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
        (leadingBlock (r.1 + 1) (by omega) (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0) ≤
        (12 * ((r.1 + 1 : ℕ) : ℝ) * Nat.clog 2 n) / (Fintype.card F : ℝ) := by
    intro r
    exact precondsxs_benes_failProb_le M (by omega : r.1 + 1 ≤ M.rank)
  calc ∑ r : Fin a,
        failProb (fun θ : (Fin (benesParamCount n) → F) × (Fin (benesParamCount n) → F) =>
          (leadingBlock (r.1 + 1) (by omega) (benesMat n θ.1 * M * benesMat n θ.2)).det ≠ 0)
      ≤ ∑ r : Fin a, (12 * ((r.1 + 1 : ℕ) : ℝ) * Nat.clog 2 n) / (Fintype.card F : ℝ) :=
        Finset.sum_le_sum fun r _ => heach r
    _ = (∑ r : Fin a, ((r.1 + 1 : ℕ) : ℝ)) * (12 * (Nat.clog 2 n : ℝ) / (Fintype.card F : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; ring
    _ = (6 * a * (a + 1) * Nat.clog 2 n : ℝ) / (Fintype.card F : ℝ) := by
        have hsum_all : ∀ m : ℕ, (∑ r : Fin m, (r.1 + 1)) * 2 = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m' ihm =>
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              linarith
        have hsumR : (∑ r : Fin a, ((r.1 + 1 : ℕ) : ℝ)) = (a : ℝ) * ((a : ℝ) + 1) / 2 := by
          have hcast : (∑ r : Fin a, ((r.1 + 1 : ℕ) : ℝ)) * 2 = (a : ℝ) * ((a : ℝ) + 1) := by
            exact_mod_cast hsum_all a
          linarith
        rw [hsumR]; ring

/-- **Lemma 5.1 (`lem:global-preconditioner`, `main.tex:846-855`)**:
For any prime `p`, matrix `M ∈ (ZMod p)^{n × n}` of rank `a`, and target error `ε > 0`, over an
explicit extension `ResField p f` of degree `d = O(log n + log(1/ε))`, uniform Beneš
preconditioners `P₀ = benesMat n θ₁`, `Q₀ = benesMat n θ₂ ∈ GL_n(ResField p f)` satisfy:
1. `det P₀ = 1`, `det Q₀ = 1`, and their lifts over `GR(p^2, d)` have determinant `1`;
2. the leading `a × a` block of `P₀ * M_ext * Q₀` is nonsingular with failure probability `≤ ε`;
3. `P₀` and `Q₀` apply to `n × s` blocks in at most `6 * n * s * Nat.clog 2 n` operations. -/
theorem global_rank_profile_preconditioner {p n : ℕ} [Fact p.Prime]
    (M : Matrix (Fin n) (Fin n) (ZMod p)) {ε : ℝ} (hε : 0 < ε) :
    let d := Nat.log p (Nat.ceil ((12 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 1) / ε)) + 1
    ∃ (f : Polynomial ℤ) (hf : f.Monic) (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))),
      f.natDegree = d ∧
      have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
      have : Finite (ResField p f) := finite_resField p f hf
      let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
      let Mext : Matrix (Fin n) (Fin n) (ResField p f) := M.map (AdjoinRoot.of _)
      failProb (fun θ : (Fin (benesParamCount n) → ResField p f) ×
          (Fin (benesParamCount n) → ResField p f) =>
          (leadingBlock M.rank (rank_le_dim M) (benesMat n θ.1 * Mext * benesMat n θ.2)).det ≠ 0) ≤
        ε ∧
      (∀ θ, (benesMat n θ : Matrix (Fin n) (Fin n) (GaloisRing p 2 f)).det = 1) ∧
      (∀ (s : ℕ) (θ : Fin (benesParamCount n) → ResField p f)
        (X : Matrix (Fin n) (Fin s) (ResField p f)),
        (applyBenesBlockM n θ X).eval fieldOpOracle = benesMat n θ * X ∧
        (applyBenesBlockM n θ X).countQueries fieldOpOracle ≤ 6 * n * s * Nat.clog 2 n) := by
  intro d
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨f, hf, hdeg, hirr⟩ := exists_monic_irreducible_mod_p p d hd
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have hfin : Finite (ResField p f) := finite_resField p f hf
  let _ : Fintype (ResField p f) := Fintype.ofFinite (ResField p f)
  refine ⟨f, hf, hirr, hdeg, ?_, fun θ => det_benesMat n θ,
    fun s θ X => ⟨eval_applyBenesBlockM n θ X, countQueries_applyBenesBlockM_le n θ X⟩⟩
  set Mext : Matrix (Fin n) (Fin n) (ResField p f) := M.map (AdjoinRoot.of _)
  have hrank_eq : Mext.rank = M.rank := Matrix.rank_map_of_field (AdjoinRoot.of _) M
  have hfp := precondsxs_benes_failProb_le (F := ResField p f) Mext (le_of_eq hrank_eq.symm)
  refine hfp.trans ?_
  have hcard : Fintype.card (ResField p f) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, ← hdeg]
    exact GaloisRing.natCard_adjoinRoot hf
  rw [hcard]
  have hnum_le : (12 * (M.rank : ℝ) * (Nat.clog 2 n : ℝ)) ≤
      12 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 1 := by
    have hrm : (M.rank : ℝ) ≤ (n : ℝ) := by
      have := Submodule.finrank_le (LinearMap.range M.mulVecLin)
      exact_mod_cast (by simpa [Matrix.rank, Module.finrank_fin_fun] using this : M.rank ≤ n)
    have hc0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow_gt : ((12 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 1) / ε) ≤ (p ^ d : ℝ) := by
    have h1 : Nat.ceil ((12 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 1) / ε) < p ^ d :=
      Nat.lt_pow_succ_log_self (Fact.out : p.Prime).one_lt _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1.le)
  have hpow_pos : (0 : ℝ) < ((p ^ d : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Fact.out : p.Prime).pos d
  rw [div_le_iff₀ hpow_pos]
  have hpow_gt' : (12 * (n : ℝ) * (Nat.clog 2 n : ℝ) + 1) ≤ ε * ((p ^ d : ℕ) : ℝ) := by
    have := (div_le_iff₀ hε).mp hpow_gt
    simpa [mul_comm, Nat.cast_pow] using this
  linarith

end Papers.arxiv_2607_05800
