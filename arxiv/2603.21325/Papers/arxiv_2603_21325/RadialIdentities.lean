module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.DunklAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Radial, Euler, and Exchange-Sum Commutation Identities

Radial and scaling commutation identities for `r∂_r`, `p_r`, `π_i`, `π^2`, `S_{ij}`, and `S`,
supporting the conformal `so(1,2)`, symmetry `\mathcal{H}_g so(N+1)`, and full dynamical
`\mathcal{H}_g so(N+1,2)` algebras in `arXiv:2603.21325v2`.

## Main declarations

- `commOp_radOp_radMomOp`: Canonical radial commutator `[r, p_r] = i` (`\eqref{Ksq-pr}`).
- `commOp_dunklMomOp_radOp`: Radial Dunkl commutator `[π_i, r] = -i x_i / r`
  (`dynCoul-archiv-final.tex:431`).
- `sum_coordOp_mul_dunklOp`, `sum_coordOp_mul_I_dunklMomOp`: Euler identity
  `x · (iπ) = r∂_r + S` (`\eqref{x.pi}`).
- `sum_exchangeMatOp_diag`: Trace `∑_i S_{ii} = N - 2S`.
- `sum_exchangeMatOp_mul_dunklMomOp`, `sum_coordOp_mul_exchangeMatOp`: Contractions of `S_{ij}`
  with `π_j` and `x_j` into commutators with `S`.
- `commOp_momSqOp_coordOp`, `commOp_momSqOp_radPowOp`: Commutators `[π^2, x_i]` and
  `[π^2, r^α]` (`dynCoul-archiv-final.tex:1401--1403`).
- `commOp_eulerOp_coordOp`, `commOp_eulerOp_dunklMomOp`, `commOp_eulerOp_momSqOp`:
  Homogeneity weights under `r∂_r`.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 3.1, Appendix A
  (`dynCoul-archiv-final.tex:1401--1403`), and Appendix B (`\eqref{x.pi}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_21325

public section

theorem commOp_eulerOp_radPowOp (N : ℕ) (α : ℝ) :
    commOp (eulerOp N) (radPowOp N α) = (α : ℂ) • radPowOp N α := by
  rw [eulerOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      coordOp i * pderivOp i * radPowOp N α - radPowOp N α * (coordOp i * pderivOp i) =
        (α : ℂ) • (coordOp i * coordOp i * radPowOp N (α - 2)) := fun i ↦ by
    have hcomm := commOp_eq_zero_iff.mp (commOp_radPowOp_coordOp (N := N) α i)
    calc coordOp i * pderivOp i * radPowOp N α - radPowOp N α * (coordOp i * pderivOp i)
        = coordOp i * (pderivOp i * radPowOp N α) -
            (radPowOp N α * coordOp i) * pderivOp i := by simp only [mul_assoc]
      _ = coordOp i * (pderivOp i * radPowOp N α) -
            (coordOp i * radPowOp N α) * pderivOp i := by rw [hcomm]
      _ = coordOp i * (pderivOp i * radPowOp N α - radPowOp N α * pderivOp i) := by
            rw [mul_assoc, ← mul_sub]
      _ = coordOp i * commOp (pderivOp i) (radPowOp N α) := by rw [← commOp_def]
      _ = (α : ℂ) • (coordOp i * coordOp i * radPowOp N (α - 2)) := by
            rw [commOp_pderivOp_radPowOp, mul_smul_comm, mul_assoc]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), ← Finset.smul_sum, ← Finset.sum_mul,
    ← radOp_sq_eq_sum_coordOp_sq, radOp_eq_radPowOp_one, mul_assoc, radPowOp_mul, radPowOp_mul]
  congr 2; ring_nf

theorem commOp_eulerOp_radOp (N : ℕ) : commOp (eulerOp N) (radOp N) = radOp N := by
  rw [radOp_eq_radPowOp_one, commOp_eulerOp_radPowOp, Complex.ofReal_one, one_smul]

theorem commOp_eulerOp_radInvOp (N : ℕ) : commOp (eulerOp N) (radInvOp N) = -radInvOp N := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_eulerOp_radPowOp, Complex.ofReal_neg,
    Complex.ofReal_one, neg_one_smul]

theorem commOp_radPowOp_radMomOp (N : ℕ) (α : ℝ) :
    commOp (radPowOp N α) (radMomOp N) = (Complex.I * (α : ℂ)) • radPowOp N (α - 1) := by
  rw [radMomOp_def, commOp_smul_right, commOp_add_right, commOp_smul_right]
  have h1 : commOp (radPowOp N α) (radInvOp N) = 0 := by
    rw [radInvOp_eq_radPowOp_neg_one, radPowOp_comm]
  have h2 : commOp (radPowOp N α) (radInvOp N * eulerOp N) =
      -((α : ℂ) • (radInvOp N * radPowOp N α)) := by
    rw [commOp_mul_right, h1, zero_mul, zero_add, commOp_antisymm (radPowOp N α) (eulerOp N),
      commOp_eulerOp_radPowOp, mul_neg, mul_smul_comm]
  rw [h1, smul_zero, add_zero, h2, radInvOp_eq_radPowOp_neg_one, radPowOp_mul,
    show -1 + α = α - 1 by ring, smul_neg, smul_smul, ← neg_smul, neg_mul, neg_neg]

/-- Canonical radial commutator `[r, p_r] = i` (`\eqref{Ksq-pr}`,
`dynCoul-archiv-final.tex:465`). -/
theorem commOp_radOp_radMomOp (N : ℕ) : commOp (radOp N) (radMomOp N) = Complex.I • 1 := by
  rw [radOp_eq_radPowOp_one, commOp_radPowOp_radMomOp, Complex.ofReal_one, mul_one, sub_self,
    radPowOp_zero]

theorem radOp_mul_radMomOp (N : ℕ) :
    radOp N * radMomOp N = (-Complex.I) • (eulerOp N + (((N : ℂ) - 1) / 2) • 1) := by
  rw [radMomOp_def, mul_smul_comm, mul_add, ← mul_assoc, radOp_mul_radInvOp, one_mul,
    mul_smul_comm, radOp_mul_radInvOp]

theorem commOp_dunklOp_radPowOp {N : ℕ} (g : ℝ) (i : Fin N) (α : ℝ) :
    commOp (dunklOp g i) (radPowOp N α) = (α : ℂ) • (coordOp i * radPowOp N (α - 2)) := by
  rw [dunklOp_def, commOp_sub_left, commOp_pderivOp_radPowOp, commOp_smul_left]
  have htail : commOp (∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j) (radPowOp N α) =
      0 := by
    rw [commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← commOp_def, commOp_mul_left, commOp_antisymm (invDiffOp i j) (radPowOp N α),
      commOp_radPowOp_invDiffOp, neg_zero, zero_mul, add_zero, swapOp_def, permOp_radPowOp_comm,
      mul_zero]
  rw [htail, smul_zero, sub_zero]

theorem commOp_dunklOp_radOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (dunklOp g i) (radOp N) = coordOp i * radInvOp N := by
  rw [radOp_eq_radPowOp_one, commOp_dunklOp_radPowOp, Complex.ofReal_one, one_smul,
    show (1 : ℝ) - 2 = -1 by norm_num, radInvOp_eq_radPowOp_neg_one]

/-- Radial Dunkl momentum commutator `[π_i, r] = -i x_i / r` (`dynCoul-archiv-final.tex:431`). -/
theorem commOp_dunklMomOp_radOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (dunklMomOp g i) (radOp N) = (-Complex.I) • (coordOp i * radInvOp N) := by
  rw [dunklMomOp_def, commOp_smul_left, commOp_dunklOp_radOp]

theorem commOp_dunklMomOp_radPowOp {N : ℕ} (g : ℝ) (i : Fin N) (α : ℝ) :
    commOp (dunklMomOp g i) (radPowOp N α) =
      (-Complex.I * (α : ℂ)) • (coordOp i * radPowOp N (α - 2)) := by
  rw [dunklMomOp_def, commOp_smul_left, commOp_dunklOp_radPowOp, smul_smul]

theorem commOp_dunklMomOp_radInvOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (dunklMomOp g i) (radInvOp N) =
      Complex.I • (coordOp i * radPowOp N (-3)) := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_dunklMomOp_radPowOp, Complex.ofReal_neg,
    Complex.ofReal_one, show (-Complex.I : ℂ) * -1 = Complex.I by ring,
    show (-1 : ℝ) - 2 = -3 by norm_num]

/-- Dunkl radial Euler identity `∑_i x_i ∇_i = r ∂_r + S` (`\eqref{x.pi}`,
`dynCoul-archiv-final.tex:1549`). -/
theorem sum_coordOp_mul_dunklOp (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, coordOp i * dunklOp g i = eulerOp N + exchangeSumOp N g := by
  simp_rw [dunklOp_def, mul_sub, Finset.sum_sub_distrib, ← eulerOp_def, mul_smul_comm,
    ← Finset.smul_sum, Finset.mul_sum]
  rw [sub_eq_add_neg, exchangeSumOp_eq_neg_half_g_sum_erase]
  congr 1
  let G : Fin N → Fin N → Op N := fun i j ↦ coordOp i * (invDiffOp i j * swapOp i j)
  have hG_pair : ∀ i j : Fin N, i ≠ j → G i j + G j i = swapOp i j := by
    intro i j hij
    dsimp [G]
    rw [invDiffOp_swap_indices j i, swapOp_comm j i, neg_mul, mul_neg,
      ← mul_assoc (coordOp i), ← mul_assoc (coordOp j), ← sub_eq_add_neg, ← sub_mul,
      ← sub_mul, coordDiff_mul_invDiffOp hij, one_mul]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G j i := by
    have h1 : ∀ H : Fin N → Fin N → Op N,
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, H i j) =
          ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then H i j else 0) := by
      intro H
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [ne_comm]
    rw [h1 G, h1 (fun i j ↦ G j i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j <;> simp [h, ne_comm]
  have hdouble : (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, swapOp i j := by
    rw [two_smul]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ hG_pair i j (Finset.mem_erase.mp hj).1.symm
  rw [← hdouble, smul_smul, show (-g / 2 : ℂ) * 2 = -(g : ℂ) by ring, neg_smul]

/-- `x · (i π) = r ∂_r + S` (`\eqref{x.pi}`, `dynCoul-archiv-final.tex:1549`). -/
theorem sum_coordOp_mul_I_dunklMomOp (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, coordOp i * (Complex.I • dunklMomOp g i) = eulerOp N + exchangeSumOp N g := by
  have h : ∀ i : Fin N, Complex.I • dunklMomOp g i = dunklOp g i := fun i ↦ by
    rw [dunklMomOp_def, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  simp_rw [h]
  exact sum_coordOp_mul_dunklOp N g

theorem sum_exchangeMatOp_diag (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, exchangeMatOp g i i = (N : ℂ) • 1 - (2 : ℂ) • exchangeSumOp N g := by
  have hex : ∀ i : Fin N, exchangeMatOp g i i =
      1 + (g : ℂ) • ∑ k ∈ Finset.univ.erase i, swapOp i k := fun i ↦ by
    rw [exchangeMatOp_def, ite_eq_left rfl]
  simp_rw [hex, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, ← Finset.smul_sum]
  rw [exchangeSumOp_eq_half_sum_erase, sub_eq_add_neg, ← neg_smul, neg_neg]

theorem sum_dunklOp_mul_coordOp (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, dunklOp g i * coordOp i =
      eulerOp N + (N : ℂ) • 1 - exchangeSumOp N g := by
  have h : ∀ i : Fin N,
      dunklOp g i * coordOp i = coordOp i * dunklOp g i + exchangeMatOp g i i := fun i ↦ by
    have hcomm := commOp_dunklOp_coordOp g i i
    rw [commOp_def] at hcomm
    rw [← hcomm]; abel
  simp_rw [h, Finset.sum_add_distrib, sum_coordOp_mul_dunklOp, sum_exchangeMatOp_diag]
  rw [two_smul ℂ (exchangeSumOp N g)]
  abel

theorem sum_coordOp_mul_dunklMomOp (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, coordOp i * dunklMomOp g i = (-Complex.I) • (eulerOp N + exchangeSumOp N g) := by
  simp_rw [dunklMomOp_def, mul_smul_comm, ← Finset.smul_sum, sum_coordOp_mul_dunklOp]

theorem sum_dunklMomOp_mul_coordOp (N : ℕ) (g : ℝ) :
    ∑ i : Fin N, dunklMomOp g i * coordOp i =
      (-Complex.I) • (eulerOp N + (N : ℂ) • 1 - exchangeSumOp N g) := by
  simp_rw [dunklMomOp_def, smul_mul_assoc, ← Finset.smul_sum, sum_dunklOp_mul_coordOp]

theorem commOp_exchangeSumOp_coordOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (exchangeSumOp N g) (coordOp i) =
      (-g : ℂ) • ∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (coordOp i) := by
  rw [exchangeSumOp_eq_neg_half_g_sum_erase, commOp_smul_left]
  have split : ∀ a : Fin N,
      (∑ b ∈ Finset.univ.erase a, commOp (swapOp a b) (coordOp i)) =
        if a = i then ∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (coordOp i)
        else commOp (swapOp i a) (coordOp i) := by
    intro a
    by_cases hai : a = i
    · subst hai; simp
    · rw [ite_eq_right hai]
      have hi_mem : i ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hai, Finset.mem_univ i⟩
      refine Finset.sum_eq_single_of_mem i hi_mem ?_ |>.trans ?_
      · intro b hb hbi
        rw [commOp_def, swapOp_coordOp, Equiv.swap_apply_of_ne_of_ne (Ne.symm hai) hbi.symm,
          sub_self]
      · rw [swapOp_comm]
  change (-g / 2 : ℂ) • commOp (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, swapOp a b)
      (coordOp i) = _
  rw [commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcom : (∑ a : Fin N, ((∑ b ∈ Finset.univ.erase a, swapOp a b) * coordOp i -
      coordOp i * ∑ b ∈ Finset.univ.erase a, swapOp a b)) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, commOp (swapOp a b) (coordOp i) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ (commOp_def _ _).symm
  rw [hcom, Finset.sum_congr rfl (fun a _ ↦ split a)]
  have hi_univ : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hi_univ, ite_eq_left rfl]
  have hrest : (∑ a ∈ Finset.univ.erase i,
      if a = i then ∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (coordOp i)
      else commOp (swapOp i a) (coordOp i)) =
      ∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (coordOp i) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp ha).1]
  rw [hrest, ← two_smul ℂ, smul_smul, show (-g / 2 : ℂ) * 2 = (-g : ℂ) by ring]

theorem commOp_dunklOp_exchangeSumOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (dunklOp g i) (exchangeSumOp N g) =
      (g : ℂ) • ∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (dunklOp g i) := by
  rw [exchangeSumOp_eq_neg_half_g_sum_erase, commOp_smul_right]
  have split : ∀ a : Fin N,
      (∑ b ∈ Finset.univ.erase a, commOp (dunklOp g i) (swapOp a b)) =
        if a = i then ∑ k ∈ Finset.univ.erase i, commOp (dunklOp g i) (swapOp i k)
        else commOp (dunklOp g i) (swapOp i a) := by
    intro a
    by_cases hai : a = i
    · subst hai; simp
    · rw [ite_eq_right hai]
      have hi_mem : i ∈ Finset.univ.erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm hai, Finset.mem_univ i⟩
      refine Finset.sum_eq_single_of_mem i hi_mem ?_ |>.trans ?_
      · intro b hb hbi
        rw [commOp_def, swapOp_dunklOp, Equiv.swap_apply_of_ne_of_ne (Ne.symm hai) hbi.symm,
          sub_self]
      · rw [swapOp_comm]
  change (-g / 2 : ℂ) • commOp (dunklOp g i)
      (∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, swapOp a b) = _
  rw [commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hsum : (∑ a : Fin N, (dunklOp g i * ∑ b ∈ Finset.univ.erase a, swapOp a b -
      (∑ b ∈ Finset.univ.erase a, swapOp a b) * dunklOp g i)) =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, commOp (dunklOp g i) (swapOp a b) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ (commOp_def _ _).symm
  rw [hsum, Finset.sum_congr rfl (fun a _ ↦ split a)]
  have hi_univ : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ _ hi_univ, ite_eq_left rfl]
  have hrest : (∑ a ∈ Finset.univ.erase i,
      if a = i then ∑ k ∈ Finset.univ.erase i, commOp (dunklOp g i) (swapOp i k)
      else commOp (dunklOp g i) (swapOp i a)) =
      ∑ k ∈ Finset.univ.erase i, commOp (dunklOp g i) (swapOp i k) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp ha).1]
  rw [hrest, ← two_smul ℂ]
  have hanti : (∑ k ∈ Finset.univ.erase i, commOp (dunklOp g i) (swapOp i k)) =
      -∑ k ∈ Finset.univ.erase i, commOp (swapOp i k) (dunklOp g i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ commOp_antisymm _ _
  rw [hanti, smul_neg, smul_neg, smul_smul, show (-g / 2 : ℂ) * 2 = -(g : ℂ) by ring, neg_smul,
    neg_neg]

theorem commOp_dunklMomOp_exchangeSumOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (dunklMomOp g i) (exchangeSumOp N g) =
      (-Complex.I) • commOp (dunklOp g i) (exchangeSumOp N g) := by
  rw [dunklMomOp_def, commOp_smul_left]

theorem sum_exchangeMatOp_mul_dunklOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, exchangeMatOp g i j * dunklOp g j =
      dunklOp g i + commOp (dunklOp g i) (exchangeSumOp N g) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMatOp_def, ite_eq_left rfl,
    add_mul, one_mul, smul_mul_assoc, Finset.sum_mul]
  have hrest : (∑ j ∈ Finset.univ.erase i, exchangeMatOp g i j * dunklOp g j) =
      -((g : ℂ) • ∑ j ∈ Finset.univ.erase i, dunklOp g i * swapOp i j) := by
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [exchangeMatOp_def, ite_eq_right hij, smul_mul_assoc, swapOp_dunklOp,
      Equiv.swap_apply_right]
  rw [hrest, add_assoc, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib,
    commOp_dunklOp_exchangeSumOp]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ (commOp_def _ _).symm

theorem sum_dunklOp_mul_exchangeMatOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, dunklOp g j * exchangeMatOp g i j =
      dunklOp g i - commOp (dunklOp g i) (exchangeSumOp N g) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMatOp_def, ite_eq_left rfl,
    mul_add, mul_one, mul_smul_comm, Finset.mul_sum]
  have hrest : (∑ j ∈ Finset.univ.erase i, dunklOp g j * exchangeMatOp g i j) =
      -((g : ℂ) • ∑ j ∈ Finset.univ.erase i, swapOp i j * dunklOp g i) := by
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hsw : dunklOp g j * swapOp i j = swapOp i j * dunklOp g i := by
      rw [swapOp_dunklOp, Equiv.swap_apply_left]
    rw [exchangeMatOp_def, ite_eq_right hij, mul_smul_comm, hsw]
  rw [hrest, add_assoc, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib,
    commOp_dunklOp_exchangeSumOp, sub_eq_add_neg, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ by rw [commOp_def, neg_sub]

theorem sum_exchangeMatOp_mul_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, exchangeMatOp g i j * dunklMomOp g j =
      dunklMomOp g i + commOp (dunklMomOp g i) (exchangeSumOp N g) := by
  simp_rw [dunklMomOp_def, mul_smul_comm, ← Finset.smul_sum, commOp_smul_left,
    sum_exchangeMatOp_mul_dunklOp, smul_add]

theorem sum_dunklMomOp_mul_exchangeMatOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, dunklMomOp g j * exchangeMatOp g i j =
      dunklMomOp g i - commOp (dunklMomOp g i) (exchangeSumOp N g) := by
  simp_rw [dunklMomOp_def, smul_mul_assoc, ← Finset.smul_sum, commOp_smul_left,
    sum_dunklOp_mul_exchangeMatOp, smul_sub]

theorem sum_coordOp_mul_exchangeMatOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, coordOp j * exchangeMatOp g i j =
      coordOp i + commOp (exchangeSumOp N g) (coordOp i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMatOp_def, ite_eq_left rfl,
    mul_add, mul_one, mul_smul_comm, Finset.mul_sum]
  have hrest : (∑ j ∈ Finset.univ.erase i, coordOp j * exchangeMatOp g i j) =
      -((g : ℂ) • ∑ j ∈ Finset.univ.erase i, swapOp i j * coordOp i) := by
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [exchangeMatOp_def, ite_eq_right hij, mul_smul_comm, swapOp_coordOp,
      Equiv.swap_apply_left]
  rw [hrest, add_assoc, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib,
    commOp_exchangeSumOp_coordOp, neg_smul]
  congr 1
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [commOp_def, neg_sub]

theorem sum_exchangeMatOp_mul_coordOp {N : ℕ} (g : ℝ) (i : Fin N) :
    ∑ j : Fin N, exchangeMatOp g i j * coordOp j =
      coordOp i - commOp (exchangeSumOp N g) (coordOp i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), exchangeMatOp_def, ite_eq_left rfl,
    add_mul, one_mul, smul_mul_assoc, Finset.sum_mul]
  have hrest : (∑ j ∈ Finset.univ.erase i, exchangeMatOp g i j * coordOp j) =
      -((g : ℂ) • ∑ j ∈ Finset.univ.erase i, coordOp i * swapOp i j) := by
    rw [← neg_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [exchangeMatOp_def, ite_eq_right hij, smul_mul_assoc, swapOp_coordOp,
      Equiv.swap_apply_right]
  rw [hrest, add_assoc, ← sub_eq_add_neg, ← smul_sub, ← Finset.sum_sub_distrib,
    commOp_exchangeSumOp_coordOp, sub_eq_add_neg, neg_smul, neg_neg]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ (commOp_def _ _).symm

/-- `[π^2, x_i] = -2i π_i` (`dynCoul-archiv-final.tex:1403`). -/
theorem commOp_momSqOp_coordOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (momSqOp N g) (coordOp i) = (-2 * Complex.I) • dunklMomOp g i := by
  rw [momSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : Fin N,
      dunklMomOp g k * dunklMomOp g k * coordOp i -
        coordOp i * (dunklMomOp g k * dunklMomOp g k) =
        (-Complex.I) • (dunklMomOp g k * exchangeMatOp g i k +
          exchangeMatOp g i k * dunklMomOp g k) := fun k ↦ by
    rw [← commOp_def, commOp_mul_left, commOp_dunklMomOp_coordOp, exchangeMatOp_symm g k i,
      mul_smul_comm, smul_mul_assoc, ← smul_add]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, sum_dunklMomOp_mul_exchangeMatOp,
    sum_exchangeMatOp_mul_dunklMomOp]
  rw [show (dunklMomOp g i - commOp (dunklMomOp g i) (exchangeSumOp N g)) +
      (dunklMomOp g i + commOp (dunklMomOp g i) (exchangeSumOp N g)) =
      (2 : ℂ) • dunklMomOp g i by rw [two_smul]; abel,
    smul_smul]
  ring_nf

/-- Radial power commutator `[π^2, r^α] = -α(α-1) r^{α-2} - 2iα r^{α-1} p_r`
(`dynCoul-archiv-final.tex:1401`). -/
theorem commOp_momSqOp_radPowOp (N : ℕ) (g α : ℝ) :
    commOp (momSqOp N g) (radPowOp N α) =
      (-((α : ℂ) * ((α : ℂ) - 1))) • radPowOp N (α - 2) -
        (2 * Complex.I * (α : ℂ)) • (radPowOp N (α - 1) * radMomOp N) := by
  rw [momSqOp_eq_neg_sum_dunklOp_sq, commOp_neg_left, commOp_def, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      dunklOp g i * dunklOp g i * radPowOp N α - radPowOp N α * (dunklOp g i * dunklOp g i) =
        (α : ℂ) • (exchangeMatOp g i i * radPowOp N (α - 2) +
          ((α : ℂ) - 2) • (coordOp i * coordOp i * radPowOp N (α - 4)) +
          (2 : ℂ) • (coordOp i * radPowOp N (α - 2) * dunklOp g i)) := fun i ↦ by
    have hsplit : dunklOp g i * dunklOp g i * radPowOp N α -
        radPowOp N α * (dunklOp g i * dunklOp g i) =
        dunklOp g i * commOp (dunklOp g i) (radPowOp N α) +
          commOp (dunklOp g i) (radPowOp N α) * dunklOp g i := by
      rw [← commOp_def, commOp_mul_left]
    rw [hsplit, commOp_dunklOp_radPowOp, mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1
    have hcomm_dunkl : dunklOp g i * (coordOp i * radPowOp N (α - 2)) =
        commOp (dunklOp g i) (coordOp i * radPowOp N (α - 2)) +
          coordOp i * radPowOp N (α - 2) * dunklOp g i := by
      rw [commOp_def]; abel
    have hcomm_prod : commOp (dunklOp g i) (coordOp i * radPowOp N (α - 2)) =
        exchangeMatOp g i i * radPowOp N (α - 2) +
          ((α : ℂ) - 2) • (coordOp i * coordOp i * radPowOp N (α - 4)) := by
      rw [commOp_mul_right, commOp_dunklOp_coordOp, commOp_dunklOp_radPowOp, mul_smul_comm,
        show (α - 2 : ℝ) - 2 = α - 4 by ring, ← mul_assoc]
      push_cast; rfl
    rw [hcomm_dunkl, hcomm_prod, two_smul ℂ]
    abel
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← Finset.sum_mul, sum_exchangeMatOp_diag, ← Finset.sum_mul, ← radOp_sq_eq_sum_coordOp_sq,
    radOp_eq_radPowOp_one, mul_assoc (radPowOp N 1), radPowOp_mul, radPowOp_mul,
    show (1 : ℝ) + (1 + (α - 4)) = α - 2 by ring]
  have hsum_cr : (∑ i : Fin N, coordOp i * radPowOp N (α - 2) * dunklOp g i) =
      radPowOp N (α - 2) * (eulerOp N + exchangeSumOp N g) := by
    rw [← sum_coordOp_mul_dunklOp N g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← commOp_eq_zero_iff.mp (commOp_radPowOp_coordOp (α - 2) i), mul_assoc]
  rw [hsum_cr]
  have hI : (2 * Complex.I * (α : ℂ)) * (-Complex.I) = (2 : ℂ) * (α : ℂ) := by
    calc (2 * Complex.I * (α : ℂ)) * (-Complex.I)
        = (2 : ℂ) * (α : ℂ) * (-(Complex.I * Complex.I)) := by ring
      _ = (2 : ℂ) * (α : ℂ) * 1 := by rw [Complex.I_mul_I, neg_neg]
      _ = (2 : ℂ) * (α : ℂ) := by ring
  have hradmom : (2 * Complex.I * (α : ℂ)) • (radPowOp N (α - 1) * radMomOp N) =
      ((α : ℂ) * ((N : ℂ) - 1)) • radPowOp N (α - 2) +
        ((α : ℂ) * 2) • (radPowOp N (α - 2) * eulerOp N) := by
    rw [radMomOp_def, mul_smul_comm, smul_smul, hI, radInvOp_eq_radPowOp_neg_one, mul_add,
      mul_smul_comm, ← mul_assoc, radPowOp_mul, show α - 1 + -1 = α - 2 by ring,
      smul_add, smul_smul, add_comm]
    congr 1
    · rw [show (2 : ℂ) * (α : ℂ) * (((N : ℂ) - 1) / 2) = (α : ℂ) * ((N : ℂ) - 1) by ring]
    · rw [show (2 : ℂ) * (α : ℂ) = (α : ℂ) * 2 by ring]
  rw [hradmom]
  have hS_comm : radPowOp N (α - 2) * exchangeSumOp N g =
      exchangeSumOp N g * radPowOp N (α - 2) :=
    (commOp_eq_zero_iff.mp (commOp_exchangeSumOp_radPowOp g (α - 2))).symm
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_add, hS_comm]
  have hinner :
      ((N : ℂ) • radPowOp N (α - 2) -
          (2 : ℂ) • (exchangeSumOp N g * radPowOp N (α - 2))) +
        ((α : ℂ) - 2) • radPowOp N (α - 2) +
        (2 : ℂ) • (radPowOp N (α - 2) * eulerOp N +
          exchangeSumOp N g * radPowOp N (α - 2)) =
      (((N : ℂ) + (α : ℂ) - 2) • radPowOp N (α - 2) +
        (2 : ℂ) • (radPowOp N (α - 2) * eulerOp N)) := by
    have hc : (N : ℂ) • radPowOp N (α - 2) + ((α : ℂ) - 2) • radPowOp N (α - 2) =
        ((N : ℂ) + (α : ℂ) - 2) • radPowOp N (α - 2) := by
      rw [← add_smul]; congr 1; ring
    rw [smul_add, ← hc]
    abel
  rw [hinner, smul_add, smul_smul, smul_smul, neg_add, sub_eq_add_neg _ (_ + _), neg_add,
    ← add_assoc]
  congr 1
  rw [← neg_smul, ← neg_smul, ← add_smul]
  congr 1; ring

/-- `[π^2, r] = -2i p_r` (`f(r) = r` specialization of `dynCoul-archiv-final.tex:1401`). -/
theorem commOp_momSqOp_radOp (N : ℕ) (g : ℝ) :
    commOp (momSqOp N g) (radOp N) = (-2 * Complex.I) • radMomOp N := by
  rw [radOp_eq_radPowOp_one, commOp_momSqOp_radPowOp, Complex.ofReal_one, sub_self, mul_zero,
    neg_zero, zero_smul, zero_sub, mul_one, show (1 : ℝ) - 1 = 0 by norm_num, radPowOp_zero,
    one_mul, ← neg_smul]
  congr 1; ring

theorem commOp_momSqOp_radInvOp (N : ℕ) (g : ℝ) :
    commOp (momSqOp N g) (radInvOp N) =
      (-2 : ℂ) • radPowOp N (-3) + (2 * Complex.I) • (radPowOp N (-2) * radMomOp N) := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_momSqOp_radPowOp, Complex.ofReal_neg, Complex.ofReal_one,
    show -((-1 : ℂ) * (-1 - 1)) = -2 by norm_num, show (-1 : ℝ) - 2 = -3 by norm_num,
    show (-1 : ℝ) - 1 = -2 by norm_num, sub_eq_add_neg, ← neg_smul]
  congr 2; ring

theorem commOp_eulerOp_coordOp {N : ℕ} (j : Fin N) :
    commOp (eulerOp N) (coordOp j) = coordOp j := by
  rw [eulerOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      coordOp i * pderivOp i * coordOp j - coordOp j * (coordOp i * pderivOp i) =
        if i = j then coordOp i else 0 := fun i ↦ by
    have hc := pderivOp_coordOp i j
    rw [commOp_def] at hc
    calc coordOp i * pderivOp i * coordOp j - coordOp j * (coordOp i * pderivOp i)
        = coordOp i * (pderivOp i * coordOp j) -
            (coordOp j * coordOp i) * pderivOp i := by simp only [mul_assoc]
      _ = coordOp i * (pderivOp i * coordOp j) -
            (coordOp i * coordOp j) * pderivOp i := by
          rw [commOp_eq_zero_iff.mp (coordOp_comm j i)]
      _ = coordOp i * (pderivOp i * coordOp j - coordOp j * pderivOp i) := by
          rw [mul_assoc, ← mul_sub]
      _ = coordOp i * (if i = j then (1 : Op N) else 0) := by rw [hc]
      _ = if i = j then coordOp i else 0 := by by_cases h : i = j <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij ↦ ite_eq_right hij)
    |>.trans ?_
  rw [ite_eq_left rfl]

theorem commOp_eulerOp_pderivOp {N : ℕ} (j : Fin N) :
    commOp (eulerOp N) (pderivOp j) = -pderivOp j := by
  rw [eulerOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin N,
      coordOp i * pderivOp i * pderivOp j - pderivOp j * (coordOp i * pderivOp i) =
        if j = i then -pderivOp i else 0 := fun i ↦ by
    have hc := pderivOp_coordOp j i
    rw [commOp_def] at hc
    calc coordOp i * pderivOp i * pderivOp j - pderivOp j * (coordOp i * pderivOp i)
        = coordOp i * (pderivOp j * pderivOp i) - pderivOp j * coordOp i * pderivOp i := by
          rw [mul_assoc, commOp_eq_zero_iff.mp (pderivOp_comm i j), mul_assoc]
      _ = -(pderivOp j * coordOp i - coordOp i * pderivOp j) * pderivOp i := by
          simp only [mul_assoc, sub_mul, neg_sub]
      _ = -((if j = i then (1 : Op N) else 0) * pderivOp i) := by rw [hc, neg_mul]
      _ = if j = i then -pderivOp i else 0 := by by_cases hij : j = i <;> simp [hij]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hij ↦ ite_eq_right hij.symm)
    |>.trans ?_
  rw [ite_eq_left rfl]

private theorem commOp_eulerOp_invDiffOp {N : ℕ} (j k : Fin N) :
    commOp (eulerOp N) (invDiffOp j k) = -invDiffOp j k := by
  by_cases hjk : j = k
  · subst hjk; simp [commOp_def]
  · rw [eulerOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin N,
        coordOp i * pderivOp i * invDiffOp j k - invDiffOp j k * (coordOp i * pderivOp i) =
          coordOp i * commOp (pderivOp i) (invDiffOp j k) := fun i ↦ by
      have hc := commOp_eq_zero_iff.mp (commOp_coordOp_invDiffOp i j k)
      rw [commOp_def, mul_sub]
      calc coordOp i * pderivOp i * invDiffOp j k - invDiffOp j k * (coordOp i * pderivOp i)
          = coordOp i * (pderivOp i * invDiffOp j k) -
              (invDiffOp j k * coordOp i) * pderivOp i := by simp only [mul_assoc]
        _ = coordOp i * (pderivOp i * invDiffOp j k) -
              (coordOp i * invDiffOp j k) * pderivOp i := by rw [← hc]
        _ = coordOp i * (pderivOp i * invDiffOp j k) -
              coordOp i * (invDiffOp j k * pderivOp i) := by simp only [mul_assoc]
    simp_rw [hterm, commOp_pderivOp_invDiffOp, ite_eq_right hjk]
    have hj_mem : j ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ j
    have hk_mem : k ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hk_mem]
    have hzero : (∑ i ∈ (Finset.univ.erase j).erase k,
        coordOp i * (if i = j then -(invDiffOp j k * invDiffOp j k)
          else if i = k then invDiffOp j k * invDiffOp j k else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [ite_eq_right hij, ite_eq_right hik, mul_zero]
    rw [hzero, add_zero, ite_eq_left rfl, ite_eq_right (Ne.symm hjk), ite_eq_left rfl, mul_neg]
    calc -(coordOp j * (invDiffOp j k * invDiffOp j k)) +
          coordOp k * (invDiffOp j k * invDiffOp j k)
        = -((coordOp j - coordOp k) * invDiffOp j k * invDiffOp j k) := by
          simp only [sub_mul, mul_assoc]; abel
      _ = -(1 * invDiffOp j k) := by rw [coordDiff_mul_invDiffOp hjk]
      _ = -invDiffOp j k := by rw [one_mul]

theorem commOp_eulerOp_dunklOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (eulerOp N) (dunklOp g i) = -dunklOp g i := by
  rw [dunklOp_def, commOp_sub_right, commOp_eulerOp_pderivOp, commOp_smul_right]
  have htail : commOp (eulerOp N)
      (∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j) =
      -(∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j) := by
    rw [commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← commOp_def, commOp_mul_right, commOp_eulerOp_invDiffOp, neg_mul,
      show commOp (eulerOp N) (swapOp i j) = 0 by
        rw [commOp_def, swapOp_def, permOp_eulerOp, sub_self],
      mul_zero, add_zero]
  rw [htail, smul_neg, sub_neg_eq_add, sub_eq_add_neg, neg_add_rev, neg_neg, add_comm]

theorem commOp_eulerOp_dunklMomOp {N : ℕ} (g : ℝ) (i : Fin N) :
    commOp (eulerOp N) (dunklMomOp g i) = -dunklMomOp g i := by
  rw [dunklMomOp_def, commOp_smul_right, commOp_eulerOp_dunklOp, smul_neg]

theorem commOp_eulerOp_momSqOp (N : ℕ) (g : ℝ) :
    commOp (eulerOp N) (momSqOp N g) = (-2 : ℂ) • momSqOp N g := by
  rw [momSqOp_def, commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← commOp_def, commOp_mul_right, commOp_eulerOp_dunklMomOp, neg_mul, mul_neg,
    show -(dunklMomOp g i * dunklMomOp g i) + -(dunklMomOp g i * dunklMomOp g i) =
      (-2 : ℂ) • (dunklMomOp g i * dunklMomOp g i) by rw [neg_smul, two_smul ℂ, neg_add]]

theorem commOp_eulerOp_radMomOp (N : ℕ) :
    commOp (eulerOp N) (radMomOp N) = -radMomOp N := by
  rw [radMomOp_def, commOp_smul_right, commOp_add_right, commOp_mul_right,
    commOp_eulerOp_radInvOp, neg_mul, commOp_self, mul_zero, add_zero, commOp_smul_right,
    commOp_eulerOp_radInvOp, smul_neg, ← neg_add, smul_neg]

end

end Papers.arxiv_2603_21325
