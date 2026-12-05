module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07905.Defs
public import Papers.arxiv_2610_07905.FermatFrobenius

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Incidence Chart, Twisted Root Equation, and Root Existence on the Fermat Cubic

This module formalizes the incidence map `Φ_k`, the weighted Hessian identity, the Frobenius twist
non-degeneracy and non-vanishing lemmas, the twisted root equation on the projective Fermat cubic,
and the root existence theorem in both odd and even dimensions from Section 8 of Gábor P. Nagy,
Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the Kasami monomials*
(`arXiv:2610.07905`).

## Main declarations

- Incidence chart and twisted root equation on the Fermat cubic:
  `FermatCubic.phiMap`, `FermatCubic.phiMap_def`, `FermatCubic.phiMap_apply`,
  `FermatCubic.hessian_weighted_sum`, `FermatCubic.iterate_frob_eq_add_mkInf_iff`,
  `FermatCubic.twist_pow_two_pow`, `FermatCubic.not_hessian_all_zero_of_twist`,
  `FermatCubic.hessian_ne_zero_of_twist`, `FermatCubic.phiMap_eq_mkAffine_of_twist`,
  `FermatCubic.twisted_root_equation`, `FermatCubic.rootEqSolvable_of_forall_exists_phiMap`.
- Root existence over finite fields of characteristic two:
  `rootEqSolvable_of_odd`, `rootEqSolvable_of_even`, `rootEqSolvable_of_kasami_params`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 8:
  `rootEqSolvable_of_odd`, `rootEqSolvable_of_even`, `rootEqSolvable_of_kasami_params`.
- Section 8.2:
  `FermatCubic.phiMap`, `FermatCubic.hessian_weighted_sum`,
  `FermatCubic.iterate_frob_eq_add_mkInf_iff`, `FermatCubic.twist_pow_two_pow`,
  `FermatCubic.not_hessian_all_zero_of_twist`, `FermatCubic.hessian_ne_zero_of_twist`,
  `FermatCubic.phiMap_eq_mkAffine_of_twist`, `FermatCubic.twisted_root_equation`,
  `FermatCubic.rootEqSolvable_of_forall_exists_phiMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07905

namespace FermatCubic

open scoped CharTwo

section TwistedRootEquation

variable {L : Type*} [Field L] [CharP L 2]

/-- The incidence map `Φ_k(P) = -(P + π^k(P)) + T₃` on the projective Fermat cubic. -/
noncomputable def phiMap (k : ℕ) (P : Point L) : Point L :=
  -(P + (frob^[k]) P) + T3

theorem phiMap_def (k : ℕ) :
    phiMap (L := L) k = fun P ↦ -(P + (frob^[k]) P) + T3 := by rfl

@[simp, grind =]
theorem phiMap_apply (k : ℕ) (P : Point L) :
    phiMap k P = -(P + (frob^[k]) P) + T3 := by rfl

private lemma iterate_frob_cubic {W T : L} (hWT : W ^ 3 + T ^ 3 = 1) (k : ℕ) :
    (W ^ (2 ^ k)) ^ 3 + (T ^ (2 ^ k)) ^ 3 = 1 := by
  have hm := (map_add (iterateFrobenius L 2 k) (W ^ 3) (T ^ 3)).symm
  simp only [iterateFrobenius_def] at hm
  rw [← pow_mul, ← pow_mul, mul_comm (2 ^ k) 3, pow_mul, pow_mul, hm, hWT, one_pow]

/-- Weighted identity `W ^ (2 ^ k + 1) * N_y + Nₓ * T ^ (2 ^ k + 1) = D₀` for the Hessian data
of an affine Fermat point `(W, T)` and its `k`-th Frobenius image `(W ^ (2 ^ k), T ^ (2 ^ k))`. -/
theorem hessian_weighted_sum {W T : L} (hWT : W ^ 3 + T ^ 3 = 1) (k : ℕ) :
    W ^ (2 ^ k + 1) * hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) +
        hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) * T ^ (2 ^ k + 1) =
      hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) := by
  have hAB : (W ^ (2 ^ k)) ^ 3 + (T ^ (2 ^ k)) ^ 3 = 1 := iterate_frob_cubic hWT k
  rw [pow_succ, pow_succ, hessianNy_def, hessianNx_def, hessianD0_def]
  calc
    W ^ (2 ^ k) * W * (W ^ 2 * T ^ (2 ^ k) + (W ^ (2 ^ k)) ^ 2 * T) +
        (T ^ 2 * W ^ (2 ^ k) + (T ^ (2 ^ k)) ^ 2 * W) * (T ^ (2 ^ k) * T)
      = W ^ (2 ^ k) * T ^ (2 ^ k) * (W ^ 3 + T ^ 3) +
          W * T * ((W ^ (2 ^ k)) ^ 3 + (T ^ (2 ^ k)) ^ 3) := by ring
    _ = W * T + W ^ (2 ^ k) * T ^ (2 ^ k) := by rw [hWT, hAB]; ring

/-- Coordinate characterization of the Frobenius twist relation
`π^n(W, T) = (W, T) + (1 : α : 0)` for `α³ = 1`. -/
theorem iterate_frob_eq_add_mkInf_iff {W T α : L} {n : ℕ} (hWT : W ^ 3 + T ^ 3 = 1)
    (hα : α ^ 3 = 1) :
    (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα ↔
      W ^ (2 ^ n) = α * W ∧ T ^ (2 ^ n) = α ^ 2 * T := by
  rw [iterate_frob_mkAffine, mkAffine_add_mkInf, mkAffine_inj]

/-- Under the Frobenius twist relation `π^n(W, T) = (W, T) + (1 : α : 0)` with `α³ = 1`, the
quantities `W * T`, `W³`, and `T³` are fixed by `x ↦ x ^ (2 ^ n)`. -/
theorem twist_pow_two_pow {W T α : L} {n : ℕ} (hWT : W ^ 3 + T ^ 3 = 1) (hα : α ^ 3 = 1)
    (htw : (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα) :
    (W * T) ^ (2 ^ n) = W * T ∧ (W ^ 3) ^ (2 ^ n) = W ^ 3 ∧ (T ^ 3) ^ (2 ^ n) = T ^ 3 := by
  obtain ⟨hWn, hTn⟩ := (iterate_frob_eq_add_mkInf_iff hWT hα).mp htw
  refine ⟨?_, ?_, ?_⟩
  · calc (W * T) ^ (2 ^ n) = W ^ (2 ^ n) * T ^ (2 ^ n) := mul_pow W T (2 ^ n)
      _ = (α * W) * (α ^ 2 * T) := by rw [hWn, hTn]
      _ = α ^ 3 * (W * T) := by ring
      _ = W * T := by rw [hα, one_mul]
  · calc (W ^ 3) ^ (2 ^ n) = (W ^ (2 ^ n)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = α ^ 3 * W ^ 3 := by rw [hWn]; ring
      _ = W ^ 3 := by rw [hα, one_mul]
  · calc (T ^ 3) ^ (2 ^ n) = (T ^ (2 ^ n)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (α ^ 3) ^ 2 * T ^ 3 := by rw [hTn]; ring
      _ = T ^ 3 := by rw [hα, one_pow, one_mul]

private lemma pow_two_eq_self_of_pow_two_pow_eq {M : Type*} [CommMonoid M] {x : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (hk : x ^ (2 ^ k) = x) (hn : x ^ (2 ^ n) = x) :
    x ^ 2 = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [(Nat.coprime_zero_left n).mp hcop, pow_one] at hn
    exact hn
  · rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [(Nat.coprime_zero_right k).mp hcop, pow_one] at hk
      exact hk
    · by_cases hle : k ≤ n
      · have hcop' : Nat.Coprime k (n - k) := by
          have h := hcop
          rwa [← Nat.sub_add_cancel hle, Nat.coprime_add_self_right] at h
        have hn' : x ^ (2 ^ (n - k)) = x := by
          calc x ^ (2 ^ (n - k)) = (x ^ (2 ^ k)) ^ (2 ^ (n - k)) := by rw [hk]
            _ = x ^ (2 ^ n) := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
            _ = x := hn
        exact pow_two_eq_self_of_pow_two_pow_eq hcop' hk hn'
      · have hle' : n ≤ k := Nat.le_of_not_ge hle
        have hcop' : Nat.Coprime (k - n) n := by
          have h := hcop
          rwa [← Nat.sub_add_cancel hle', Nat.coprime_add_self_left] at h
        have hk' : x ^ (2 ^ (k - n)) = x := by
          calc x ^ (2 ^ (k - n)) = (x ^ (2 ^ n)) ^ (2 ^ (k - n)) := by rw [hn]
            _ = x ^ (2 ^ k) := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle']
            _ = x := hk
        exact pow_two_eq_self_of_pow_two_pow_eq hcop' hk' hn
termination_by k + n
decreasing_by all_goals omega

/-- Under the Frobenius twist relation and `Nat.Coprime k n`, the Hessian data `D₀`, `Nₓ`, and
`N_y` of `(W, T)` and `(W ^ (2 ^ k), T ^ (2 ^ k))` never vanish simultaneously when `W, T ≠ 0`. -/
theorem not_hessian_all_zero_of_twist {W T α : L} (hW : W ≠ 0) (hT : T ≠ 0)
    (hWT : W ^ 3 + T ^ 3 = 1) {k n : ℕ} (hcop : Nat.Coprime k n) (hα : α ^ 3 = 1)
    (htw : (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα) :
    ¬ (hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) = 0 ∧
        hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) = 0 ∧
        hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) = 0) := by
  rintro ⟨hD0, hNx, -⟩
  obtain ⟨hWTn, hW3n, -⟩ := twist_pow_two_pow hWT hα htw
  have hWTk : (W * T) ^ (2 ^ k) = W * T := by
    rw [hessianD0_def, ← mul_pow] at hD0
    exact (CharTwo.add_eq_zero.mp hD0).symm
  have hWT2 : (W * T) ^ 2 = W * T :=
    pow_two_eq_self_of_pow_two_pow_eq hcop hWTk hWTn
  have hWT1 : W * T = 1 :=
    mul_left_cancel₀ (mul_ne_zero hW hT) (by rw [← sq, hWT2, mul_one])
  have hNx_eq : T ^ 2 * W ^ (2 ^ k) = (T ^ (2 ^ k)) ^ 2 * W := by
    rw [hessianNx_def] at hNx
    exact CharTwo.add_eq_zero.mp hNx
  have hW3k : (W ^ 3) ^ (2 ^ k) = W ^ 3 := by
    calc (W ^ 3) ^ (2 ^ k)
        = (W ^ (2 ^ k)) ^ 3 * 1 := by rw [← pow_mul, mul_comm, pow_mul, mul_one]
      _ = (W ^ (2 ^ k)) ^ 3 * (W * T) ^ 2 := by rw [hWT1, one_pow]
      _ = W ^ 2 * (W ^ (2 ^ k)) ^ 2 * (T ^ 2 * W ^ (2 ^ k)) := by ring
      _ = W ^ 2 * (W ^ (2 ^ k)) ^ 2 * ((T ^ (2 ^ k)) ^ 2 * W) := by rw [hNx_eq]
      _ = (W ^ (2 ^ k) * T ^ (2 ^ k)) ^ 2 * W ^ 3 := by ring
      _ = ((W * T) ^ (2 ^ k)) ^ 2 * W ^ 3 := by rw [← mul_pow]
      _ = W ^ 3 := by rw [hWT1, one_pow, one_pow, one_mul]
  have hW3_sq : (W ^ 3) ^ 2 = W ^ 3 :=
    pow_two_eq_self_of_pow_two_pow_eq hcop hW3k hW3n
  have hW3_one : W ^ 3 = 1 :=
    mul_left_cancel₀ (pow_ne_zero 3 hW) (by rw [← sq, hW3_sq, mul_one])
  have hT3_zero : T ^ 3 = 0 := by
    have h1 : 1 + T ^ 3 = 1 := by simpa [hW3_one] using hWT
    have h2 := congr_arg ((1 : L) + ·) h1
    simpa [← add_assoc] using h2
  exact hT ((pow_eq_zero_iff three_ne_zero).mp hT3_zero)

private lemma hessian_pair_cubic {W T : L} (hWT : W ^ 3 + T ^ 3 = 1) (k : ℕ) :
    (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ^ 3 +
        (hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ^ 3 +
        (hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ^ 3 = 0 := by
  have hcub₁ : W ^ 3 + T ^ 3 + (1 : L) ^ 3 = 0 := by
    rw [hWT, one_pow, CharTwo.add_self_eq_zero]
  have hcub₂ : (W ^ (2 ^ k)) ^ 3 + (T ^ (2 ^ k)) ^ 3 + (1 : L) ^ 3 = 0 := by
    rw [iterate_frob_cubic hWT k, one_pow, CharTwo.add_self_eq_zero]
  have h := projHessian_cubic hcub₁ hcub₂
  rwa [projHessianX_one, projHessianY_one, projHessianZ_one] at h

private lemma mkAffine_add_iterate_frob_eq_mkProj {W T : L} (hWT : W ^ 3 + T ^ 3 = 1) (k : ℕ)
    (hne : (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)),
        hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)),
        hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ≠ (0, 0, 0)) :
    mkAffine W T hWT + (frob^[k]) (mkAffine W T hWT) =
      mkProj (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)))
        (hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)))
        (hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)))
        hne (hessian_pair_cubic hWT k) := by
  have hne₃ : (projHessianX W T 1 (W ^ (2 ^ k)) (T ^ (2 ^ k)) 1,
      projHessianY W T 1 (W ^ (2 ^ k)) (T ^ (2 ^ k)) 1,
      projHessianZ W T 1 (W ^ (2 ^ k)) (T ^ (2 ^ k)) 1) ≠ (0, 0, 0) := by
    rwa [projHessianX_one, projHessianY_one, projHessianZ_one]
  rw [iterate_frob_mkAffine, mkAffine_def, mkAffine_def, mkProj_add_mkProj _ _ _ _ hne₃,
    mkProj_eq_mkProj_iff]
  exact ⟨1, one_ne_zero, by rw [one_mul, projHessianX_one],
    by rw [one_mul, projHessianY_one], by rw [one_mul, projHessianZ_one]⟩

/-- Non-vanishing of all three Hessian coordinates `D₀`, `Nₓ`, and `N_y` when `Φ_k(W, T)` is not
`3`-torsion and `(W, T)` satisfies the Frobenius twist relation. -/
theorem hessian_ne_zero_of_twist {W T α : L} (hW : W ≠ 0) (hT : T ≠ 0)
    (hWT : W ^ 3 + T ^ 3 = 1) {k n : ℕ} (hcop : Nat.Coprime k n) (hα : α ^ 3 = 1)
    (htw : (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα)
    (hnt : (3 : ℕ) • phiMap k (mkAffine W T hWT) ≠ 0) :
    hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) ≠ 0 ∧
      hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) ≠ 0 ∧
      hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) ≠ 0 := by
  set Q := mkAffine W T hWT
  set D0 := hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k))
  set Nx := hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k))
  set Ny := hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k))
  have hall := not_hessian_all_zero_of_twist hW hT hWT hcop hα htw
  have hne : (Nx, Ny, D0) ≠ (0, 0, 0) := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact hall ⟨h.2.2, h.1, h.2.1⟩
  have hS3 : (3 : ℕ) • (Q + (frob^[k]) Q) ≠ 0 := by
    intro h0
    apply hnt
    have h3 : (3 : ℕ) • phiMap k Q = -((3 : ℕ) • (Q + (frob^[k]) Q)) + (3 : ℕ) • T3 := by
      rw [phiMap_apply]
      abel
    rw [h3, three_nsmul_T3, add_zero, h0, neg_zero]
  have hD0 : D0 ≠ 0 := by
    intro hD0_eq
    have hproj := mkAffine_add_iterate_frob_eq_mkProj hWT k hne
    rw [mkProj_eq_mkInf_of_eq_zero hne (hessian_pair_cubic hWT k) hD0_eq] at hproj
    apply hS3
    rw [hproj, three_nsmul_mkInf]
  have hsum : Q + (frob^[k]) Q =
      mkAffine (Nx / D0) (Ny / D0)
        (hessian_cubic_div hWT (iterate_frob_cubic hWT k) hD0) := by
    rw [show Q = mkAffine W T hWT from rfl, iterate_frob_mkAffine]
    exact mkAffine_add_mkAffine hWT (iterate_frob_cubic hWT k) hD0
  have hnot_tor : ¬ (Nx / D0 = 0 ∨ Ny / D0 = 0) := by
    rw [← three_nsmul_mkAffine_eq_zero_iff (Nx / D0) (Ny / D0)
      (hessian_cubic_div hWT (iterate_frob_cubic hWT k) hD0), ← hsum]
    exact hS3
  refine ⟨hD0, fun hNx ↦ hnot_tor (Or.inl ?_), fun hNy ↦ hnot_tor (Or.inr ?_)⟩
  · simp [hNx]
  · simp [hNy]

/-- Explicit affine coordinates `(Nₓ / N_y, D₀ / N_y)` of `Φ_k(W, T)` under the Frobenius twist
and non-`3`-torsion hypotheses. -/
theorem phiMap_eq_mkAffine_of_twist {W T α : L} (hW : W ≠ 0) (hT : T ≠ 0)
    (hWT : W ^ 3 + T ^ 3 = 1) {k n : ℕ} (hcop : Nat.Coprime k n) (hα : α ^ 3 = 1)
    (htw : (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα)
    (hnt : (3 : ℕ) • phiMap k (mkAffine W T hWT) ≠ 0) :
    ∃ hpq : (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) /
          hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ^ 3 +
        (hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) /
          hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ^ 3 = 1,
      phiMap k (mkAffine W T hWT) =
        mkAffine
          (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) /
            hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)))
          (hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) /
            hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)))
          hpq := by
  obtain ⟨hD0, hNx, hNy⟩ := hessian_ne_zero_of_twist hW hT hWT hcop hα htw hnt
  have hcub := hessian_pair_cubic hWT k
  have hne : (hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)),
      hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k)),
      hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k))) ≠ (0, 0, 0) :=
    fun h ↦ hD0 (by simp only [Prod.mk.injEq] at h; exact h.2.2)
  refine ⟨div_cubic_of_proj hNy (by rw [← hcub]; ring), ?_⟩
  rw [phiMap_apply, mkAffine_add_iterate_frob_eq_mkProj hWT k hne]
  exact neg_mkProj_add_T3 hNx hNy hD0 hcub

/-- Twisted root equation on the Fermat cubic: if `(W, T)` has nonzero coordinates, satisfies
`π^n(W, T) = (W, T) + (1 : α : 0)` with `α³ = 1` and `Nat.Coprime k n`, and `Φ_k(W, T)` is not
`3`-torsion, then `Φ_k(W, T) = (p, q)` with `p, q ≠ 0` and
`W ^ (2 ^ k + 1) + p * T ^ (2 ^ k + 1) = q`. -/
theorem twisted_root_equation {W T α : L} (hW : W ≠ 0) (hT : T ≠ 0) (hWT : W ^ 3 + T ^ 3 = 1)
    {k n : ℕ} (hcop : Nat.Coprime k n) (hα : α ^ 3 = 1)
    (htw : (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα)
    (hnt : (3 : ℕ) • phiMap k (mkAffine W T hWT) ≠ 0) :
    ∃ (p q : L) (hpq : p ^ 3 + q ^ 3 = 1),
      p ≠ 0 ∧ q ≠ 0 ∧ phiMap k (mkAffine W T hWT) = mkAffine p q hpq ∧
        W ^ (2 ^ k + 1) + p * T ^ (2 ^ k + 1) = q := by
  obtain ⟨hD0, hNx, hNy⟩ := hessian_ne_zero_of_twist hW hT hWT hcop hα htw hnt
  obtain ⟨hpq, hphi⟩ := phiMap_eq_mkAffine_of_twist hW hT hWT hcop hα htw hnt
  set Ny := hessianNy W T (W ^ (2 ^ k)) (T ^ (2 ^ k))
  set p := hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) / Ny
  set q := hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) / Ny
  refine ⟨p, q, hpq, div_ne_zero hNx hNy, div_ne_zero hD0 hNy, hphi, ?_⟩
  apply mul_right_cancel₀ hNy
  calc (W ^ (2 ^ k + 1) + p * T ^ (2 ^ k + 1)) * Ny
      = W ^ (2 ^ k + 1) * Ny + (p * Ny) * T ^ (2 ^ k + 1) := by ring
    _ = W ^ (2 ^ k + 1) * Ny +
          hessianNx W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) * T ^ (2 ^ k + 1) := by
        rw [div_mul_cancel₀ _ hNy]
    _ = hessianD0 W T (W ^ (2 ^ k)) (T ^ (2 ^ k)) := hessian_weighted_sum hWT k
    _ = q * Ny := (div_mul_cancel₀ _ hNy).symm

end TwistedRootEquation

/-- Reduction of `RootEqSolvable m K` to producing twisted `Φ_k`-preimages over an extension
`L / K` whose coordinate cubes descend to `K`. -/
theorem rootEqSolvable_of_forall_exists_phiMap {K L : Type*} [Field K] [CharP K 2]
    [Field L] [CharP L 2] [Algebra K L] {k n m : ℕ} (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m)
    (hex : ∀ p q : K, p ≠ 0 → q ≠ 0 → (hpq : p ^ 3 + q ^ 3 = 1) →
      ∃ (W T α : L) (hWT : W ^ 3 + T ^ 3 = 1) (hα : α ^ 3 = 1),
        W ≠ 0 ∧ T ≠ 0 ∧ W ^ 3 ∈ Set.range (algebraMap K L) ∧
          T ^ 3 ∈ Set.range (algebraMap K L) ∧
          (frob^[n]) (mkAffine W T hWT) = mkAffine W T hWT + mkInf α hα ∧
          phiMap k (mkAffine W T hWT) = map (algebraMap K L) (mkAffine p q hpq)) :
    RootEqSolvable m K := by
  rw [rootEqSolvable_iff]
  intro p q hp hq hpq
  obtain ⟨W, T, α, hWT, hα, hW, hT, ⟨w, hw⟩, ⟨z, hz⟩, htw, hphi⟩ := hex p q hp hq hpq
  let f : K →+* L := algebraMap K L
  have hfpq : (f p) ^ 3 + (f q) ^ 3 = 1 := by
    simpa [map_add, map_pow] using congr_arg f hpq
  have hnt : (3 : ℕ) • phiMap k (mkAffine W T hWT) ≠ 0 := by
    rw [hphi, map_mkAffine, Ne, three_nsmul_mkAffine_eq_zero_iff]
    rintro (hfp | hfq)
    · exact hp ((map_eq_zero f).mp hfp)
    · exact hq ((map_eq_zero f).mp hfq)
  obtain ⟨p', q', hpq', -, -, hphi', hroot⟩ :=
    twisted_root_equation hW hT hWT hcop hα htw hnt
  have hpq_eq : p' = f p ∧ q' = f q := by
    rw [← mkAffine_inj (h₁ := hpq') (h₂ := hfpq), ← hphi', hphi, map_mkAffine]
  rcases hpq_eq with ⟨rfl, rfl⟩
  refine ⟨w, z, ?_, ?_⟩
  · apply f.injective
    rw [map_add, map_one, hw, hz, hWT]
  · apply f.injective
    rw [map_add, map_mul, map_pow, map_pow, hw, hz, ← pow_mul, ← pow_mul, ← hm, hroot]

end FermatCubic

/-! ### Root existence in odd and even dimensions -/

section RootExistence

open FermatCubic

private lemma iterate_frob_nsmul {L : Type*} [Field L] [CharP L 2] (k j : ℕ) (P : Point L) :
    (frob^[k]) (j • P) = j • (frob^[k]) P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_nsmul, Function.iterate_succ_apply']

private lemma iterate_frob_add {L : Type*} [Field L] [CharP L 2] (k : ℕ) (P Q : Point L) :
    (frob^[k]) (P + Q) = (frob^[k]) P + (frob^[k]) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iterate_frob_zero {L : Type*} [Field L] [CharP L 2] (k : ℕ) :
    (frob^[k]) (0 : Point L) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma three_nsmul_phiMap_of_eq_zero {L : Type*} [Field L] [CharP L 2] {P : Point L}
    (hP : (3 : ℕ) • P = 0) (k : ℕ) :
    (3 : ℕ) • phiMap k P = 0 := by
  have h3 : (3 : ℕ) • phiMap k P =
      -((3 : ℕ) • P + (3 : ℕ) • (frob^[k]) P) + (3 : ℕ) • T3 := by
    rw [phiMap_apply]
    abel
  rw [h3, three_nsmul_T3, add_zero, hP, zero_add, ← iterate_frob_nsmul, hP,
    iterate_frob_zero, neg_zero]

/-- Odd-dimension root existence on the Fermat cubic: if `Fintype.card K = 2 ^ n` with `n` odd,
`Nat.Coprime k n`, and `2 ^ k + 1 = 3 * m`, then `RootEqSolvable m K` holds. -/
theorem rootEqSolvable_of_odd {K : Type*} [Field K] [Fintype K] [CharP K 2] {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : Odd n) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) :
    RootEqSolvable m K := by
  refine rootEqSolvable_of_forall_exists_phiMap (L := K) hcop hm ?_
  intro p q hp hq hpq
  set P := mkAffine p q hpq
  obtain ⟨Q, hQ⟩ := (bijective_neg_add_iterate_frob_add_T3 hK hn hcop).surjective P
  have hphiQ : phiMap k Q = P := hQ
  have hP3 : (3 : ℕ) • P ≠ 0 := by
    rw [Ne, three_nsmul_mkAffine_eq_zero_iff]
    rintro (rfl | rfl)
    · exact hp rfl
    · exact hq rfl
  have hQ3 : (3 : ℕ) • Q ≠ 0 :=
    fun h0 ↦ hP3 (by rw [← hphiQ]; exact three_nsmul_phiMap_of_eq_zero h0 k)
  rcases eq_mkAffine_or_eq_mkInf Q with (⟨W, T, hWT, rfl⟩ | ⟨a, ha, rfl⟩)
  · have hWT_ne : ¬ (W = 0 ∨ T = 0) := by
      rwa [← three_nsmul_mkAffine_eq_zero_iff W T hWT]
    refine ⟨W, T, 1, hWT, one_pow 3, fun h0 ↦ hWT_ne (Or.inl h0),
      fun h0 ↦ hWT_ne (Or.inr h0), ⟨W ^ 3, rfl⟩, ⟨T ^ 3, rfl⟩, ?_, ?_⟩
    · rw [iterate_frob_eq_self hK, mkInf_one, add_zero]
    · rw [hphiQ, Algebra.algebraMap_self, map_id]
  · exact absurd (three_nsmul_mkInf a ha) hQ3

private lemma odd_of_two_pow_add_one_eq_three_mul {k m : ℕ} (hm : 2 ^ k + 1 = 3 * m) :
    Odd k := by
  by_contra hk
  rw [Nat.not_odd_iff_even] at hk
  rcases hk with ⟨r, rfl⟩
  have hmod : 2 ^ (r + r) + 1 ≡ 1 + 1 [MOD 3] := by
    rw [← two_mul, pow_mul]
    simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow r).add_right 1
  rw [hm] at hmod
  have h0 : (3 * m) % 3 = 2 % 3 := hmod
  omega

private lemma exists_cube_eq {L : Type*} [Field L] [IsAlgClosed L] (c : L) :
    ∃ W : L, W ^ 3 = c := by
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_aeval_eq_zero L
    (Polynomial.X ^ 3 - Polynomial.C c) (by
      rw [Polynomial.degree_sub_C (by simp), Polynomial.degree_X_pow]
      decide)
  refine ⟨W, sub_eq_zero.mp ?_⟩
  simpa using hW

private lemma factorG_frob_map {K L : Type*} [Field K] [CharP K 2] [Field L] [CharP L 2]
    (f : K →+* L) (k : ℕ) (P : Point K) :
    factorG k frob (map f P) = map f (factorG k frob P) := by
  have hfrob : frob (map f P) = map f (frob P) := by
    simpa using iterate_frob_map f 1 P
  rw [factorG_def, factorG_def, map_sub, (map f).map_zsmul, (map f).map_zsmul, hfrob]

/-- Even-dimension root existence on the Fermat cubic: if `Fintype.card K = 2 ^ n` with `n` even,
`Nat.Coprime k n`, `2 ^ k + 1 = 3 * m`, and `Nat.Coprime m (2 ^ n - 1)`, then
`RootEqSolvable m K` holds. -/
theorem rootEqSolvable_of_even {K : Type*} [Field K] [Fintype K] [CharP K 2] {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : Even n) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1)) :
    RootEqSolvable m K := by
  have hk : Odd k := odd_of_two_pow_add_one_eq_three_mul hm
  let L := AlgebraicClosure K
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  let f : K →+* L := algebraMap K L
  refine rootEqSolvable_of_forall_exists_phiMap (L := L) hcop hm ?_
  intro p q hp hq hpq
  set P : Point K := mkAffine p q hpq
  set R : Point K := T3 - P
  have hP3 : (3 : ℕ) • P ≠ 0 := by
    rw [Ne, three_nsmul_mkAffine_eq_zero_iff]
    rintro (rfl | rfl)
    · exact hp rfl
    · exact hq rfl
  have hR3 : (3 : ℕ) • R ≠ 0 := by
    have h3 : (3 : ℕ) • R = (3 : ℕ) • T3 - (3 : ℕ) • P := by
      rw [show R = T3 - P from rfl]
      abel
    rw [h3, three_nsmul_T3, zero_sub, neg_ne_zero]
    exact hP3
  obtain ⟨Y, hGY⟩ := (bijective_factorG_point hK hn hk hm hcopm).surjective R
  have hY3 : (3 : ℕ) • Y ≠ 0 := by
    intro h0
    apply hR3
    rw [← hGY, ← map_nsmul, h0, map_zero]
  rcases eq_mkAffine_or_eq_mkInf Y with (⟨x, y, hxy, hY_eq⟩ | ⟨a, ha, hY_eq⟩)
  · have hxy_ne : ¬ (x = 0 ∨ y = 0) := by
      rw [← three_nsmul_mkAffine_eq_zero_iff x y hxy, ← hY_eq]
      exact hY3
    have hx : x ≠ 0 := fun h0 ↦ hxy_ne (Or.inl h0)
    have hy : y ≠ 0 := fun h0 ↦ hxy_ne (Or.inr h0)
    have hfx : f x ≠ 0 := (map_ne_zero f).mpr hx
    have hfy : f y ≠ 0 := (map_ne_zero f).mpr hy
    have hfxy : (f x) ^ 3 + (f y) ^ 3 = 1 := by
      simpa [map_add, map_pow] using congr_arg f hxy
    obtain ⟨W, hW_cub⟩ := exists_cube_eq ((f x + 1) / (f x + f y))
    set T : L := W⁻¹ * ((1 + f x + f y) / (f x + f y))
    have hWT : W ^ 3 + T ^ 3 = 1 := quotient_cubic hfy hfxy hW_cub
    have hT_cub : T ^ 3 = (f y + 1) / (f x + f y) := quotientT_cub hfy hfxy hW_cub
    set Q : Point L := mkAffine W T hWT
    have hQY : Q + frob Q = map f Y := by
      rw [hY_eq, map_mkAffine]
      exact mkAffine_add_frob_quotient hfx hfy hfxy hW_cub
    have hQk : Q + (frob^[k]) Q = T3 - map f P := by
      calc Q + (frob^[k]) Q
          = factorG k frob Q + frob (factorG k frob Q) :=
            (add_factorG frob frob_frob hk Q).symm
        _ = factorG k frob (Q + frob Q) := by
            rw [add_factorG frob frob_frob hk Q, factorG_add frob frob_frob hk Q]
        _ = factorG k frob (map f Y) := by rw [hQY]
        _ = map f (factorG k frob Y) := factorG_frob_map f k Y
        _ = map f (T3 - P) := by rw [hGY]
        _ = T3 - map f P := by rw [map_sub, map_T3]
    have hphiQ : phiMap k Q = map f P := by
      rw [phiMap_apply, hQk]
      abel
    have hmapP3 : (3 : ℕ) • map f P ≠ 0 := by
      intro h0
      apply hP3
      exact map_injective f (by rw [map_nsmul, h0, map_zero])
    have hQ3 : (3 : ℕ) • Q ≠ 0 :=
      fun h0 ↦ hmapP3 (by rw [← hphiQ]; exact three_nsmul_phiMap_of_eq_zero h0 k)
    have hWT_ne : ¬ (W = 0 ∨ T = 0) := by
      rw [← three_nsmul_mkAffine_eq_zero_iff W T hWT]
      exact hQ3
    have hker : ((frob^[n]) Q - Q) + frob ((frob^[n]) Q - Q) = 0 := by
      rw [map_sub, ← Function.iterate_succ_apply' frob n Q, Function.iterate_succ_apply frob n Q]
      calc ((frob^[n]) Q - Q) + ((frob^[n]) (frob Q) - frob Q)
          = ((frob^[n]) Q + (frob^[n]) (frob Q)) - (Q + frob Q) := by abel
        _ = (frob^[n]) (Q + frob Q) - (Q + frob Q) := by rw [iterate_frob_add]
        _ = (frob^[n]) (map f Y) - map f Y := by rw [hQY]
        _ = map f ((frob^[n]) Y) - map f Y := by rw [iterate_frob_map]
        _ = map f Y - map f Y := by rw [iterate_frob_eq_self hK Y]
        _ = 0 := sub_self _
    obtain ⟨α, hα, hdiff⟩ := (add_frob_eq_zero_iff ((frob^[n]) Q - Q)).mp hker
    have htw : (frob^[n]) Q = Q + mkInf α hα := by
      rw [← hdiff]
      abel
    refine ⟨W, T, α, hWT, hα, fun h0 ↦ hWT_ne (Or.inl h0), fun h0 ↦ hWT_ne (Or.inr h0),
      ⟨(x + 1) / (x + y), ?_⟩, ⟨(y + 1) / (x + y), ?_⟩, htw, hphiQ⟩
    · change f ((x + 1) / (x + y)) = W ^ 3
      rw [hW_cub, map_div₀, map_add, map_one, map_add]
    · change f ((y + 1) / (x + y)) = T ^ 3
      rw [hT_cub, map_div₀, map_add, map_one, map_add]
  · exfalso
    apply hY3
    rw [hY_eq, three_nsmul_mkInf]

/-- Root existence on the Fermat cubic: if `Fintype.card K = 2 ^ n`, `Nat.Coprime k n`,
`2 ^ k + 1 = 3 * m`, and in even dimension `Nat.Coprime m (2 ^ n - 1)`, then
`RootEqSolvable m K` holds. -/
theorem rootEqSolvable_of_kasami_params {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k m : ℕ} (hK : Fintype.card K = 2 ^ n) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (heven : Even n → Nat.Coprime m (2 ^ n - 1)) :
    RootEqSolvable m K := by
  rcases Nat.even_or_odd n with hn | hn
  · exact rootEqSolvable_of_even hK hn hcop hm (heven hn)
  · exact rootEqSolvable_of_odd hK hn hcop hm

end RootExistence

end Papers.arxiv_2610_07905
