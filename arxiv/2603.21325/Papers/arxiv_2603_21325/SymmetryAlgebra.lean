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

public import Papers.arxiv_2603_21325.RadialIdentities
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Symmetry Algebra of the Calogero--Coulomb Model

Dunkl angular momentum `L_{ij}`, angular Casimir `H_Ω`, repaired Laplace--Runge--Lenz vector
`A^γ_i`, the deformed `\mathcal{H}_g so(N)` and `\mathcal{H}_g so(N+1)` symmetry algebras, and
their energy-eigenspace realization from Section 2.2 of `arXiv:2603.21325v2` (`\eqref{Lij}`--
`\eqref{H-cas}`).

## Formalization notes
- `\eqref{Agamma}` (`dynCoul-archiv-final.tex:264`): `-i/2 [π_i, S]` repaired to `+i/2 [π_i, S]`.
- `\eqref{comLL}` (`dynCoul-archiv-final.tex:292-293`): sign repaired to match `\eqref{comLLt}`.
- `\eqref{crosLL}` (`dynCoul-archiv-final.tex:309`), `\eqref{crosLLt}` (`372-373`): `- S_{kl}`
  repaired to `+ i S_{kl}` (resp. `+ i \tilde S_{kl}`).
- `\eqref{comLA}` (`dynCoul-archiv-final.tex:296`, `314-315`): `+i (...)` repaired to `-i (...)`.
- `\eqref{H-cas}` (`dynCoul-archiv-final.tex:395`): `-2 / γ^2` repaired to `-(γ^2 / 2)`.
-/

namespace Papers.arxiv_2603_21325

public section

/-! ### Dunkl Angular Momentum, Angular Hamiltonian, and Repaired LRL Vector -/

/-- Dunkl angular momentum `L_{ij} = x_i π_j - x_j π_i` (`\eqref{Lij}`,
`dynCoul-archiv-final.tex:260`). -/
noncomputable def dunklAngMomOp {N : ℕ} (g : ℝ) (i j : Fin N) : Op N :=
  coordOp i * dunklMomOp g j - coordOp j * dunklMomOp g i
theorem dunklAngMomOp_def {N : ℕ} (g : ℝ) (i j : Fin N) : dunklAngMomOp g i j =
    coordOp i * dunklMomOp g j - coordOp j * dunklMomOp g i := by rw [dunklAngMomOp]
@[simp] theorem dunklAngMomOp_self {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklAngMomOp g i i = 0 := by rw [dunklAngMomOp_def, sub_self]
theorem dunklAngMomOp_antisymm {N : ℕ} (g : ℝ) (i j : Fin N) : dunklAngMomOp g j i =
    -dunklAngMomOp g i j := by rw [dunklAngMomOp_def, dunklAngMomOp_def, neg_sub]
theorem dunklAngMomOp_free_limit {N : ℕ} (i j : Fin N) : dunklAngMomOp 0 i j =
    (-Complex.I) • (coordOp i * pderivOp j - coordOp j * pderivOp i) := by
  simp only [dunklAngMomOp_def, dunklMomOp_def, dunklOp_def, Complex.ofReal_zero, zero_smul,
    sub_zero, mul_smul_comm, ← smul_sub]

/-- Squared Dunkl angular momentum `L^2 = ∑_{i<j} L_{ij}^2` (`\eqref{CsoN}`). -/
noncomputable def angMomSqOp (N : ℕ) (g : ℝ) : Op N := ∑ i : Fin N,
  ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), dunklAngMomOp g i j * dunklAngMomOp g i j
theorem angMomSqOp_def (N : ℕ) (g : ℝ) : angMomSqOp N g = ∑ i : Fin N, ∑ j ∈
    Finset.univ.filter (fun j : Fin N ↦ i < j), dunklAngMomOp g i j * dunklAngMomOp g i j := by
  rw [angMomSqOp]

/-- Angular Calogero Hamiltonian `H_Ω = L^2 + S(S - N + 2)` (`\eqref{CsoN}`). -/
noncomputable def angHamOp (N : ℕ) (g : ℝ) : Op N :=
  angMomSqOp N g + exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) - 2) • 1)
theorem angHamOp_def (N : ℕ) (g : ℝ) : angHamOp N g = angMomSqOp N g +
    exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) - 2) • 1) := by rw [angHamOp]

/-- Repaired Dunkl Laplace--Runge--Lenz vector `A^γ_i` (`\eqref{Agamma}`,
`dynCoul-archiv-final.tex:263-264`), with the corrected exchange commutator sign
`+(i/2)[π_i, S]`. -/
noncomputable def lrlVecOp {N : ℕ} (g γ : ℝ) (i : Fin N) : Op N :=
  (1 / 2 : ℂ) • ∑ j : Fin N, anticommOp (dunklAngMomOp g i j) (dunklMomOp g j) +
    (Complex.I / 2 : ℂ) • commOp (dunklMomOp g i) (exchangeSumOp N g) -
    (γ : ℂ) • (coordOp i * radInvOp N)
theorem lrlVecOp_def {N : ℕ} (g γ : ℝ) (i : Fin N) : lrlVecOp g γ i =
    (1 / 2 : ℂ) • ∑ j : Fin N, anticommOp (dunklAngMomOp g i j) (dunklMomOp g j) +
      (Complex.I / 2 : ℂ) • commOp (dunklMomOp g i) (exchangeSumOp N g) -
      (γ : ℂ) • (coordOp i * radInvOp N) := by rw [lrlVecOp]

/-- Squared Laplace--Runge--Lenz vector `(A^γ)^2 = ∑_i (A^γ_i)^2` (`\eqref{Agamma-sq}`). -/
noncomputable def lrlVecSqOp (N : ℕ) (g γ : ℝ) : Op N :=
  ∑ i : Fin N, lrlVecOp g γ i * lrlVecOp g γ i
theorem lrlVecSqOp_def (N : ℕ) (g γ : ℝ) :
    lrlVecSqOp N g γ = ∑ i : Fin N, lrlVecOp g γ i * lrlVecOp g γ i := by rw [lrlVecSqOp]

/-! ### Core `\mathcal{H}_g so(N)` Identities -/

private theorem mul_eq_swap_sub_commOp {N : ℕ} (A B : Op N) : B * A = A * B - commOp A B := by
  rw [commOp_def]; abel
private theorem dunklMomOp_mul_coordOp {N : ℕ} (g : ℝ) (a b : Fin N) : dunklMomOp g a *
    coordOp b = coordOp b * dunklMomOp g a - Complex.I • exchangeMatOp g a b := by
  rw [mul_eq_swap_sub_commOp (coordOp b), commOp_antisymm, commOp_dunklMomOp_coordOp]; module
private theorem commOp_of_permOp_comm {N : ℕ} (g : ℝ) (A : Op N)
    (hp : ∀ σ : Equiv.Perm (Fin N), permOp σ * A = A * permOp σ) (j k : Fin N) :
    commOp A (exchangeMatOp g j k) = 0 := by
  have hs (a b : Fin N) : commOp A (swapOp a b) = 0 := by
    rw [commOp_eq_zero_iff, swapOp_def, (hp (Equiv.swap a b)).symm]
  by_cases hjk : j = k
  · subst hjk; rw [exchangeMatOp_def, ite_eq_left rfl, commOp_add_right, commOp_one_right,
      zero_add, commOp_smul_right, commOp_def, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun a _ ↦ by rw [← commOp_def, hs],
      smul_zero]
  · rw [exchangeMatOp_def, ite_eq_right hjk, commOp_smul_right, hs, smul_zero]
private theorem commOp_momSqOp_dunklMomOp {N : ℕ} (g : ℝ) (k : Fin N) :
    commOp (momSqOp N g) (dunklMomOp g k) = 0 := by
  rw [momSqOp_def, commOp_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [← commOp_def, commOp_mul_left, commOp_dunklMomOp, mul_zero, zero_mul, add_zero]
private theorem exchangeMatOp_mul_dunklMomOp_sub {N : ℕ} (g : ℝ) (i j k : Fin N) :
    exchangeMatOp g i j * dunklMomOp g k - exchangeMatOp g i k * dunklMomOp g j =
      dunklMomOp g k * exchangeMatOp g i j - dunklMomOp g j * exchangeMatOp g i k := by
  have h := commOp_jacobi (dunklMomOp g k) (dunklMomOp g j) (coordOp i)
  rw [commOp_dunklMomOp, show commOp (coordOp i) 0 = 0 by simp [commOp_def], add_zero,
    commOp_antisymm (coordOp i), commOp_dunklMomOp_coordOp, commOp_dunklMomOp_coordOp,
    exchangeMatOp_symm g j i, exchangeMatOp_symm g k i, commOp_smul_right, commOp_neg_right,
    commOp_smul_right, ← smul_neg, ← smul_add, smul_eq_zero] at h
  have h0 := h.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  rw [commOp_def, commOp_def] at h0; rw [← sub_eq_zero, ← neg_zero, ← h0]; noncomm_ring
private theorem coord_exchangeMat_dunklMom_sub {N : ℕ} (g : ℝ) (a b k l : Fin N) :
    coordOp a * exchangeMatOp g b k * dunklMomOp g l - coordOp a * exchangeMatOp g b l *
      dunklMomOp g k = coordOp a * dunklMomOp g l * exchangeMatOp g b k -
        coordOp a * dunklMomOp g k * exchangeMatOp g b l := by
  simpa only [mul_sub, ← mul_assoc] using congrArg (coordOp a * ·)
    (exchangeMatOp_mul_dunklMomOp_sub g b k l)

/-- `[L_{ij}, x_k] = -i (x_i S_{jk} - x_j S_{ik})` (`dynCoul-archiv-final.tex:314-315`,
exact sign). -/
theorem commOp_dunklAngMomOp_coordOp {N : ℕ} (g : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (coordOp k) = (-Complex.I) • (coordOp i * exchangeMatOp g j k -
      coordOp j * exchangeMatOp g i k) := by
  simp only [dunklAngMomOp_def, commOp_sub_left, commOp_mul_left, coordOp_comm _ k, zero_mul,
    add_zero, commOp_dunklMomOp_coordOp, mul_smul_comm, ← smul_sub]

/-- `[L_{ij}, π_k] = -i (π_i S_{jk} - π_j S_{ik})`. -/
theorem commOp_dunklAngMomOp_dunklMomOp {N : ℕ} (g : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (dunklMomOp g k) = (-Complex.I) •
      (dunklMomOp g i * exchangeMatOp g j k - dunklMomOp g j * exchangeMatOp g i k) := by
  have h := exchangeMatOp_mul_dunklMomOp_sub g k i j
  rw [exchangeMatOp_symm g k i, exchangeMatOp_symm g k j] at h
  simp only [dunklAngMomOp_def, commOp_sub_left, commOp_mul_left, commOp_dunklMomOp g _ k,
    mul_zero, zero_add, commOp_antisymm (coordOp _), commOp_dunklMomOp_coordOp,
    exchangeMatOp_symm g k _, smul_mul_assoc, neg_mul]
  rw [show dunklMomOp g i * exchangeMatOp g j k - dunklMomOp g j * exchangeMatOp g i k =
    -(exchangeMatOp g i k * dunklMomOp g j - exchangeMatOp g j k * dunklMomOp g i) by
      rw [h, neg_sub]]; module

/-- Crossing identity `L_{ij} x_k + L_{jk} x_i + L_{ki} x_j = 0`
(`dynCoul-archiv-final.tex:314-315`). -/
theorem dunklAngMomOp_crossing_coordOp {N : ℕ} (g : ℝ) (i j k : Fin N) :
    dunklAngMomOp g i j * coordOp k + dunklAngMomOp g j k * coordOp i +
      dunklAngMomOp g k i * coordOp j = 0 := by
  have hc (a b : Fin N) := commOp_eq_zero_iff.mp (coordOp_comm a b)
  simp only [dunklAngMomOp_def, sub_mul, mul_assoc, dunklMomOp_mul_coordOp, mul_sub,
    mul_smul_comm]
  simp only [← mul_assoc]; rw [hc i k, hc j k, hc j i, exchangeMatOp_symm g k j,
    exchangeMatOp_symm g k i, exchangeMatOp_symm g j i]; module

/-- Crossing identity `L_{ij} π_k + L_{jk} π_i + L_{ki} π_j = 0`
(`dynCoul-archiv-final.tex:314-315`). -/
theorem dunklAngMomOp_crossing_dunklMomOp {N : ℕ} (g : ℝ) (i j k : Fin N) :
    dunklAngMomOp g i j * dunklMomOp g k + dunklAngMomOp g j k * dunklMomOp g i +
      dunklAngMomOp g k i * dunklMomOp g j = 0 := by
  have hp (a b : Fin N) := commOp_eq_zero_iff.mp (commOp_dunklMomOp g a b)
  simp only [dunklAngMomOp_def, sub_mul, mul_assoc]; rw [hp j k, hp k i, hp i j]; noncomm_ring

theorem commOp_dunklAngMomOp_radPowOp {N : ℕ} (g : ℝ) (i j : Fin N) (α : ℝ) :
    commOp (dunklAngMomOp g i j) (radPowOp N α) = 0 := by
  simp only [dunklAngMomOp_def, commOp_sub_left, commOp_mul_left, commOp_antisymm (coordOp _),
    commOp_radPowOp_coordOp, commOp_dunklMomOp_radPowOp, neg_zero, zero_mul, add_zero,
    mul_smul_comm, ← mul_assoc, commOp_eq_zero_iff.mp (coordOp_comm i j), sub_self]
theorem commOp_dunklAngMomOp_radOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklAngMomOp g i j) (radOp N) = 0 := by
  rw [radOp_eq_radPowOp_one, commOp_dunklAngMomOp_radPowOp]
theorem commOp_dunklAngMomOp_radInvOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklAngMomOp g i j) (radInvOp N) = 0 := by
  rw [radInvOp_eq_radPowOp_neg_one, commOp_dunklAngMomOp_radPowOp]
private theorem commOp_eulerOp_dunklAngMomOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (eulerOp N) (dunklAngMomOp g i j) = 0 := by
  simp only [dunklAngMomOp_def, commOp_sub_right, commOp_mul_right, commOp_eulerOp_coordOp,
    commOp_eulerOp_dunklMomOp]; noncomm_ring
theorem commOp_dunklAngMomOp_momSqOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (dunklAngMomOp g i j) (momSqOp N g) = 0 := by
  simp only [commOp_antisymm _ (momSqOp N g), dunklAngMomOp_def, commOp_sub_right,
    commOp_mul_right, commOp_momSqOp_dunklMomOp, commOp_momSqOp_coordOp, mul_zero, add_zero]
  simp [commOp_eq_zero_iff.mp (commOp_dunklMomOp g i j)]

/-- Conservation of Dunkl angular momentum `[H_γ, L_{ij}] = 0` (`\eqref{comHLA}`). -/
theorem commOp_coulombHam_dunklAngMomOp {N : ℕ} (g γ : ℝ) (i j : Fin N) :
    commOp (coulombHam N g γ) (dunklAngMomOp g i j) = 0 := by
  simp only [coulombHam_def, commOp_sub_left, commOp_smul_left, commOp_antisymm (momSqOp N g),
    commOp_dunklAngMomOp_momSqOp, commOp_antisymm (radInvOp N), commOp_dunklAngMomOp_radInvOp,
    neg_zero, smul_zero, sub_self]

/-- Deformed `so(N)` commutator `[L_{ij}, L_{kl}]` (`\eqref{comLL}`, repaired to match
`\eqref{comLLt}`). -/
theorem commOp_dunklAngMomOp {N : ℕ} (g : ℝ) (i j k l : Fin N) :
    commOp (dunklAngMomOp g i j) (dunklAngMomOp g k l) = Complex.I • (
      dunklAngMomOp g i k * exchangeMatOp g l j + dunklAngMomOp g j l * exchangeMatOp g k i -
      dunklAngMomOp g i l * exchangeMatOp g k j - dunklAngMomOp g j k * exchangeMatOp g l i) := by
  rw [dunklAngMomOp_def g k l, commOp_sub_right, commOp_mul_right, commOp_mul_right,
    commOp_dunklAngMomOp_coordOp, commOp_dunklAngMomOp_dunklMomOp, commOp_dunklAngMomOp_coordOp,
    commOp_dunklAngMomOp_dunklMomOp]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← smul_sub, ← smul_add]
  rw [show ∀ X : Op N, Complex.I • X = (-Complex.I) • (-X) by intro; module]; congr 1
  simp only [dunklAngMomOp_def, sub_mul]; rw [exchangeMatOp_symm g l j, exchangeMatOp_symm g k i,
    exchangeMatOp_symm g k j, exchangeMatOp_symm g l i, ← sub_eq_zero, ← sub_self (0 : Op N)]
  nth_rw 1 [← sub_eq_zero.mpr (coord_exchangeMat_dunklMom_sub g i j k l)]
  rw [← sub_eq_zero.mpr (coord_exchangeMat_dunklMom_sub g j i k l)]; noncomm_ring

/-- Repaired crossing relation `L_{ij}(L_{kl} + i S_{kl}) + cyc(i,j,k) = 0` (`\eqref{crosLL}`,
repaired with `+i S_{kl}`). -/
theorem dunklAngMomOp_crossing {N : ℕ} (g : ℝ) (i j k l : Fin N) :
    dunklAngMomOp g i j * (dunklAngMomOp g k l + Complex.I • exchangeMatOp g k l) +
      dunklAngMomOp g j k * (dunklAngMomOp g i l + Complex.I • exchangeMatOp g i l) +
      dunklAngMomOp g k i * (dunklAngMomOp g j l + Complex.I • exchangeMatOp g j l) = 0 := by
  let L := dunklAngMomOp (N := N) g; let x := coordOp (N := N)
  let p := dunklMomOp (N := N) g; let S := exchangeMatOp (N := N) g
  have hsp (a b c : Fin N) : L a b * (L c l + Complex.I • S c l) = L a b * x c * p l -
      x l * (L a b * p c) - commOp (L a b) (x l) * p c + Complex.I • (L a b * S c l) := by
    dsimp [L, x, p, S]; rw [mul_add, mul_smul_comm, dunklAngMomOp_def g c l, commOp_def]
    noncomm_ring
  have hcs : commOp (L i j) (x l) * p k + commOp (L j k) (x l) * p i + commOp (L k i) (x l) *
      p j = Complex.I • (L i j * S k l + L j k * S i l + L k i * S j l) := by
    dsimp [L, x, p, S]; simp only [commOp_dunklAngMomOp_coordOp, smul_mul_assoc, ← smul_add]
    rw [show ∀ A : Op N, (-Complex.I) • A = Complex.I • (-A) by intro; module]; congr 1
    simp only [dunklAngMomOp_def, sub_mul]; rw [exchangeMatOp_symm g j l,
      exchangeMatOp_symm g i l, exchangeMatOp_symm g k l, ← sub_eq_zero,
      show (0 : Op N) = -(0 + 0 + 0) by simp]
    nth_rw 1 [← sub_eq_zero.mpr (coord_exchangeMat_dunklMom_sub g i l j k)]
    nth_rw 1 [← sub_eq_zero.mpr (coord_exchangeMat_dunklMom_sub g j l k i)]
    rw [← sub_eq_zero.mpr (coord_exchangeMat_dunklMom_sub g k l i j)]; noncomm_ring
  change L i j * (L k l + Complex.I • S k l) + L j k * (L i l + Complex.I • S i l) +
    L k i * (L j l + Complex.I • S j l) = 0; rw [hsp i j k, hsp j k i, hsp k i j]
  trans (L i j * x k + L j k * x i + L k i * x j) * p l - x l * (L i j * p k + L j k * p i +
      L k i * p j) - ((commOp (L i j) (x l) * p k + commOp (L j k) (x l) * p i +
      commOp (L k i) (x l) * p j) - Complex.I • (L i j * S k l + L j k * S i l + L k i * S j l))
  · simp only [add_mul, mul_add, smul_add]; module
  · dsimp [L, x, p, S]; rw [dunklAngMomOp_crossing_coordOp, dunklAngMomOp_crossing_dunklMomOp,
      hcs, zero_mul, mul_zero, sub_self, sub_self, sub_zero]

/-! ### Angular Casimir `H_Ω` Identity and Commutators -/

/-- Relation `H_Ω = r^2 π^2 + r∂_r(r∂_r + N - 2)` (`dynCoul-archiv-final.tex:326`,
`\eqref{pisq}`). -/
theorem angHamOp_eq_radSq_momSq_add_euler (N : ℕ) (g : ℝ) : angHamOp N g =
    radOp N * radOp N * momSqOp N g + eulerOp N * (eulerOp N + ((N : ℂ) - 2) • 1) := by
  let x := coordOp (N := N); let p := dunklMomOp (N := N) g; let S := exchangeSumOp N g
  let E := eulerOp N; let R := radOp N; let M := momSqOp N g
  have ht1 : (∑ i : Fin N, ∑ j : Fin N, x i * p j * (x i * p j)) = R * R * M -
      Complex.I • ((∑ i : Fin N, x i * p i) + ∑ i : Fin N, x i * commOp (p i) S) := by
    simp_rw [show ∀ i j : Fin N, x i * p j * (x i * p j) = x i * x i * (p j * p j) -
        Complex.I • (x i * (exchangeMatOp g j i * p j)) by
      intro i j; dsimp [x, p]; rw [mul_assoc (coordOp i), ← mul_assoc (dunklMomOp g j),
        dunklMomOp_mul_coordOp]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        mul_assoc], Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_mul_sum]
    dsimp [x, p, R, M, S]; rw [← radOp_sq_eq_sum_coordOp_sq, ← momSqOp_def]; congr 2
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [exchangeMatOp_symm g _ i]
    rw [← Finset.mul_sum, sum_exchangeMatOp_mul_dunklMomOp, mul_add]
  have ht2 : (∑ i : Fin N, ∑ j : Fin N, x i * p j * (x j * p i)) = (-Complex.I) •
      ((E + ((N : ℂ) - 1) • 1) * (∑ i : Fin N, x i * p i)) +
      Complex.I • ∑ i : Fin N, x i * (S * p i) := by
    have hxc (i : Fin N) : x i * (E + (N : ℂ) • 1) = (E + ((N : ℂ) - 1) • 1) * x i := by
      have h := mul_eq_swap_sub_commOp E (x i); dsimp [E, x] at h
      rw [commOp_eulerOp_coordOp] at h; dsimp [E, x]
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h]; module
    have hrow (i : Fin N) : (∑ j : Fin N, x i * p j * (x j * p i)) = (-Complex.I) •
        ((E + ((N : ℂ) - 1) • 1) * (x i * p i)) + Complex.I • (x i * (S * p i)) := by
      simp_rw [show ∀ j : Fin N, x i * p j * (x j * p i) = x i * (p j * x j) * p i by
        intro; noncomm_ring, ← Finset.sum_mul, ← Finset.mul_sum]; dsimp [x, p, S]
      rw [sum_dunklMomOp_mul_coordOp, mul_smul_comm, smul_mul_assoc, show x i * (E + (N : ℂ) • 1
        - S) * p i = (E + ((N : ℂ) - 1) • 1) * (x i * p i) - x i * (S * p i) by
          rw [mul_sub, sub_mul, hxc i]; noncomm_ring]; module
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  have hsq : (2 : ℂ) • angMomSqOp N g = (2 : ℂ) • (R * R * M + E * (E + ((N : ℂ) - 2) • 1) -
      S * (S - ((N : ℂ) - 2) • 1)) := by
    rw [angMomSqOp_def, sum_filter_lt_eq_half _ fun i j ↦ by
      rw [dunklAngMomOp_antisymm g j i, neg_mul_neg]]
    simp_rw [show ∀ i : Fin N, (∑ j ∈ Finset.univ.erase i, dunklAngMomOp g i j * dunklAngMomOp g
        i j) = ∑ j : Fin N, dunklAngMomOp g i j * dunklAngMomOp g i j by
      intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dunklAngMomOp_self, zero_mul,
        zero_add], show ∀ i j : Fin N, dunklAngMomOp g i j * dunklAngMomOp g i j = x i * p j *
        (x i * p j) - x i * p j * (x j * p i) - x j * p i * (x i * p j) + x j * p i * (x j * p i)
        by intro i j; rw [dunklAngMomOp_def]; dsimp [x, p]; noncomm_ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ x j * p i * (x i * p j)), Finset.sum_comm (f := fun i j ↦
      x j * p i * (x j * p i)), show ∀ A B : Op N, A - B - B + A = (2 : ℂ) • (A - B) by
      intros; module, ht1, ht2]
    have hcs : (∑ i : Fin N, x i * commOp (p i) S) + ∑ i : Fin N, x i * (S * p i) =
        (∑ i : Fin N, x i * p i) * S := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [commOp_def]; noncomm_ring
    congr 1; rw [show ∀ A B C D F : Op N, (A - Complex.I • (B + C)) - ((-Complex.I) • D +
        Complex.I • F) = A - Complex.I • B - Complex.I • (C + F) + Complex.I • D by
      intros; module, hcs]
    dsimp [x, p, S, E]; rw [sum_coordOp_mul_dunklMomOp]; simp only [smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, add_mul, mul_add, mul_sub, mul_one,
      one_mul]; module
  have hh := congrArg ((1 / 2 : ℂ) • ·) hsq
  simp only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at hh
  rw [angHamOp_def, hh]; noncomm_ring

/-- `[H_Ω, L_{ij}] = 0` (`\eqref{CsoN}`, `dynCoul-archiv-final.tex:330`). -/
theorem commOp_angHamOp_dunklAngMomOp {N : ℕ} (g : ℝ) (i j : Fin N) :
    commOp (angHamOp N g) (dunklAngMomOp g i j) = 0 := by
  simp [angHamOp_eq_radSq_momSq_add_euler, commOp_add_left, commOp_mul_left, commOp_smul_left,
    commOp_antisymm (radOp N), commOp_dunklAngMomOp_radOp, commOp_antisymm (momSqOp N g),
    commOp_dunklAngMomOp_momSqOp, commOp_eulerOp_dunklAngMomOp]

theorem commOp_angHamOp_exchangeSumOp (N : ℕ) (g : ℝ) :
    commOp (angHamOp N g) (exchangeSumOp N g) = 0 := by
  simp [angHamOp_eq_radSq_momSq_add_euler, commOp_add_left, commOp_mul_left, commOp_smul_left,
    commOp_antisymm (radOp N), commOp_exchangeSumOp_radOp, commOp_antisymm (momSqOp N g),
    commOp_exchangeSumOp_momSqOp, commOp_antisymm (eulerOp N), commOp_exchangeSumOp_eulerOp]

private theorem commOp_coulombHam_angHamOp (N : ℕ) (g γ : ℝ) :
    commOp (coulombHam N g γ) (angHamOp N g) = 0 := by
  simp only [angHamOp_def, commOp_add_right, commOp_mul_right, commOp_sub_right, commOp_antisymm
    (coulombHam N g γ) (exchangeSumOp N g), commOp_exchangeSumOp_coulombHam, commOp_smul_right,
    commOp_one_right, neg_zero, smul_zero, sub_self, mul_zero, zero_mul, add_zero]
  rw [angMomSqOp_def, commOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← commOp_def, commOp_mul_right, commOp_coulombHam_dunklAngMomOp]; simp

/-! ### Laplace--Runge--Lenz Vector Identities -/

private noncomputable def eulerShiftOp (N : ℕ) : Op N := eulerOp N + (((N : ℂ) - 1) / 2) • 1
private noncomputable def shiftHamOp (N : ℕ) (g γ : ℝ) : Op N :=
  momSqOp N g - (γ : ℂ) • radInvOp N
private theorem commOp_eulerShiftOp_eq {N : ℕ} (A : Op N) :
    commOp (eulerShiftOp N) A = commOp (eulerOp N) A := by
  rw [eulerShiftOp, commOp_add_left, commOp_smul_left, commOp_one_left, smul_zero, add_zero]
private theorem commOp_eulerShiftOp_shiftHamOp (N : ℕ) (g γ : ℝ) : commOp (eulerShiftOp N)
    (shiftHamOp N g γ) = (-2 : ℂ) • momSqOp N g + (γ : ℂ) • radInvOp N := by
  rw [commOp_eulerShiftOp_eq, shiftHamOp, commOp_sub_right, commOp_eulerOp_momSqOp,
    commOp_smul_right, commOp_eulerOp_radInvOp, smul_neg, sub_neg_eq_add]
private theorem commOp_shiftHamOp_coordOp {N : ℕ} (g γ : ℝ) (a : Fin N) :
    commOp (shiftHamOp N g γ) (coordOp a) = (-2 * Complex.I) • dunklMomOp g a := by
  rw [shiftHamOp, commOp_sub_left, commOp_momSqOp_coordOp, commOp_smul_left,
    commOp_radInvOp_coordOp, smul_zero, sub_zero]
private theorem commOp_dunklMomOp_shiftHamOp {N : ℕ} (g γ : ℝ) (a : Fin N) :
    commOp (dunklMomOp g a) (shiftHamOp N g γ) =
      (-Complex.I * (γ : ℂ)) • (coordOp a * radPowOp N (-3)) := by
  rw [shiftHamOp, commOp_sub_right, commOp_antisymm (dunklMomOp g a), commOp_momSqOp_dunklMomOp,
    neg_zero, zero_sub, commOp_smul_right, commOp_dunklMomOp_radInvOp, smul_smul, ← neg_smul]
  congr 1; ring
private theorem radSq_mul_radPow_neg_three (N : ℕ) : radOp N * radOp N * radPowOp N (-3) =
    radInvOp N := by
  rw [radOp_eq_radPowOp_one, mul_assoc, radPowOp_mul, radPowOp_mul, radInvOp_eq_radPowOp_neg_one]
  congr 1; norm_num
private theorem commOp_momSqOp_radInvOp_eulerShift (N : ℕ) (g : ℝ) : commOp (momSqOp N g)
    (radInvOp N) = (-2 : ℂ) • radPowOp N (-3) + (2 : ℂ) • (radPowOp N (-3) * eulerShiftOp N) := by
  rw [commOp_momSqOp_radInvOp, radMomOp_def, mul_smul_comm, smul_smul, mul_add, mul_smul_comm,
    ← mul_assoc, radInvOp_eq_radPowOp_neg_one, radPowOp_mul, show (-2 : ℝ) + -1 = -3 by norm_num,
    eulerShiftOp, mul_add, mul_smul_comm, mul_one,
    show (2 * Complex.I) * (-Complex.I) = 2 by rw [mul_neg, mul_assoc, Complex.I_mul_I]; ring]

private theorem lrlVecOp_eq_aux {N : ℕ} (g γ : ℝ) (i : Fin N) : lrlVecOp g γ i =
    coordOp i * shiftHamOp N g γ + Complex.I • (eulerShiftOp N * dunklMomOp g i) := by
  have h1 : (∑ j : Fin N, dunklAngMomOp g i j * dunklMomOp g j) = coordOp i * momSqOp N g +
      Complex.I • ((eulerOp N + exchangeSumOp N g) * dunklMomOp g i) := by
    simp_rw [show ∀ j : Fin N, dunklAngMomOp g i j * dunklMomOp g j = coordOp i * (dunklMomOp g j
        * dunklMomOp g j) - coordOp j * dunklMomOp g j * dunklMomOp g i by
      intro j; rw [dunklAngMomOp_def, sub_mul, mul_assoc (coordOp i), mul_assoc (coordOp j),
        commOp_eq_zero_iff.mp (commOp_dunklMomOp g i j)]; noncomm_ring, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← momSqOp_def, sum_coordOp_mul_dunklMomOp,
      smul_mul_assoc]; module
  have h2 : (∑ j : Fin N, commOp (dunklAngMomOp g i j) (dunklMomOp g j)) = (-Complex.I) •
      (((N : ℂ) - 1) • dunklMomOp g i + (commOp (dunklMomOp g i) (exchangeSumOp N g) -
        (2 : ℂ) • (dunklMomOp g i * exchangeSumOp N g))) := by
    simp_rw [commOp_dunklAngMomOp_dunklMomOp g i _ _, ← Finset.smul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_exchangeMatOp_diag, sum_dunklMomOp_mul_exchangeMatOp]
    congr 1; rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]; module
  rw [lrlVecOp_def]; simp_rw [show ∀ j : Fin N, anticommOp (dunklAngMomOp g i j) (dunklMomOp g j)
    = (2 : ℂ) • (dunklAngMomOp g i j * dunklMomOp g j) - commOp (dunklAngMomOp g i j)
    (dunklMomOp g j) by intro j; rw [anticommOp_def, commOp_def]; module, Finset.sum_sub_distrib,
    ← Finset.smul_sum, h1, h2, shiftHamOp, eulerShiftOp, mul_sub, mul_smul_comm]
  simp only [add_mul, smul_mul_assoc, one_mul, commOp_def, smul_add, smul_sub, smul_smul]; module

private theorem dunklMomOp_mul_eulerShiftOp {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklMomOp g i * eulerShiftOp N = (eulerShiftOp N + 1) * dunklMomOp g i := by
  rw [mul_eq_swap_sub_commOp (eulerShiftOp N), commOp_eulerShiftOp_eq, commOp_eulerOp_dunklMomOp]
  noncomm_ring

/-- Conservation of the repaired LRL vector `[H_γ, A^γ_i] = 0` (`\eqref{comHLA}`). -/
theorem commOp_coulombHam_lrlVecOp {N : ℕ} (g γ : ℝ) (i : Fin N) :
    commOp (coulombHam N g γ) (lrlVecOp g γ i) = 0 := by
  have hHx : commOp (coulombHam N g γ) (coordOp i) = (-Complex.I) • dunklMomOp g i := by
    rw [coulombHam_def, commOp_sub_left, commOp_smul_left, commOp_smul_left,
      commOp_momSqOp_coordOp, commOp_radInvOp_coordOp, smul_zero, sub_zero, smul_smul]; module
  have hHp : commOp (coulombHam N g γ) (dunklMomOp g i) =
      (Complex.I * (γ : ℂ)) • (coordOp i * radPowOp N (-3)) := by
    rw [coulombHam_def, commOp_sub_left, commOp_smul_left, commOp_smul_left,
      commOp_momSqOp_dunklMomOp, commOp_antisymm (radInvOp N), commOp_dunklMomOp_radInvOp,
      smul_zero, zero_sub, smul_neg, neg_neg, smul_smul, mul_comm]
  have hHB : commOp (coulombHam N g γ) (shiftHamOp N g γ) =
      ((γ : ℂ) / 2) • commOp (momSqOp N g) (radInvOp N) := by
    simp only [coulombHam_def, shiftHamOp, commOp_sub_left, commOp_sub_right, commOp_smul_left,
      commOp_smul_right, commOp_self, smul_zero, sub_zero, zero_sub,
      commOp_antisymm (radInvOp N) (momSqOp N g)]; module
  have hHD : commOp (coulombHam N g γ) (eulerShiftOp N) = shiftHamOp N g γ := by
    rw [coulombHam_def, commOp_antisymm]; simp only [commOp_sub_right, commOp_smul_right,
      commOp_eulerShiftOp_eq, commOp_eulerOp_momSqOp, commOp_eulerOp_radInvOp, shiftHamOp]; module
  have hDeul : eulerShiftOp N * (coordOp i * radPowOp N (-3)) = coordOp i * (radPowOp N (-3) *
      eulerShiftOp N) - (2 : ℂ) • (coordOp i * radPowOp N (-3)) := by
    rw [mul_eq_swap_sub_commOp (coordOp i * _), commOp_antisymm, commOp_eulerShiftOp_eq,
      commOp_mul_right, commOp_eulerOp_coordOp, commOp_eulerOp_radPowOp, mul_smul_comm,
      ← mul_assoc (coordOp i)]; push_cast; module
  have hBp : dunklMomOp g i * shiftHamOp N g γ = shiftHamOp N g γ * dunklMomOp g i +
      (-Complex.I * (γ : ℂ)) • (coordOp i * radPowOp N (-3)) := by
    rw [← commOp_dunklMomOp_shiftHamOp, commOp_def]; noncomm_ring
  rw [lrlVecOp_eq_aux, commOp_add_right, commOp_mul_right, commOp_smul_right, commOp_mul_right,
    hHx, hHB, hHD, hHp, commOp_momSqOp_radInvOp_eulerShift]
  simp only [mul_add, mul_smul_comm, smul_mul_assoc, hBp, smul_add, smul_smul,
    ← mul_assoc (coordOp i), hDeul, mul_neg, neg_mul, neg_neg, show Complex.I * (Complex.I *
      (γ : ℂ)) = -(γ : ℂ) by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]]; module

/-- `[L_{ij}, A^γ_k] = -i (A^γ_i S_{jk} - A^γ_j S_{ik})` (`\eqref{comLA}`, repaired sign). -/
theorem commOp_dunklAngMomOp_lrlVecOp {N : ℕ} (g γ : ℝ) (i j k : Fin N) :
    commOp (dunklAngMomOp g i j) (lrlVecOp g γ k) = (-Complex.I) •
      (lrlVecOp g γ i * exchangeMatOp g j k - lrlVecOp g γ j * exchangeMatOp g i k) := by
  have hB : commOp (dunklAngMomOp g i j) (shiftHamOp N g γ) = 0 := by
    rw [shiftHamOp, commOp_sub_right, commOp_dunklAngMomOp_momSqOp, commOp_smul_right,
      commOp_dunklAngMomOp_radInvOp, smul_zero, sub_zero]
  have hSB (a : Fin N) : shiftHamOp N g γ * exchangeMatOp g a k =
      exchangeMatOp g a k * shiftHamOp N g γ := commOp_eq_zero_iff.mp (by
    rw [shiftHamOp, commOp_sub_left, commOp_of_permOp_comm g _ (fun σ ↦ permOp_momSqOp σ g),
      commOp_smul_left, radInvOp_eq_radPowOp_neg_one,
      commOp_of_permOp_comm g _ (fun σ ↦ permOp_radPowOp σ (-1)), smul_zero, sub_zero])
  rw [lrlVecOp_eq_aux, commOp_add_right, commOp_mul_right, hB, mul_zero, add_zero,
    commOp_dunklAngMomOp_coordOp, commOp_smul_right, commOp_mul_right, commOp_antisymm
    (dunklAngMomOp g i j), commOp_eulerShiftOp_eq, commOp_eulerOp_dunklAngMomOp, neg_zero,
    zero_mul, zero_add, commOp_dunklAngMomOp_dunklMomOp, lrlVecOp_eq_aux, lrlVecOp_eq_aux]
  simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, hSB]; module

/-- `[A^γ_i, A^γ_j] = -2i H_γ L_{ij}` (`\eqref{comAA}`, `dynCoul-archiv-final.tex:299`). -/
theorem commOp_lrlVecOp {N : ℕ} (g γ : ℝ) (i j : Fin N) :
    commOp (lrlVecOp g γ i) (lrlVecOp g γ j) =
      (-2 * Complex.I) • (coulombHam N g γ * dunklAngMomOp g i j) := by
  let x := coordOp (N := N); let p := dunklMomOp (N := N) g; let D := eulerShiftOp N
  let B := shiftHamOp N g γ; let M := momSqOp N g
  have h1 : commOp (x i * B) (x j * B) = (-2 * Complex.I) • (dunklAngMomOp g i j * B) := by
    dsimp [x, B]; rw [commOp_mul_left, commOp_mul_right, commOp_mul_right, coordOp_comm i j,
      commOp_self, commOp_antisymm (coordOp i), commOp_shiftHamOp_coordOp,
      commOp_shiftHamOp_coordOp, dunklAngMomOp_def]; simp only [zero_mul, mul_zero, zero_add,
      add_zero, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, sub_mul, mul_assoc]; module
  have h2 : commOp (Complex.I • (D * p i)) (Complex.I • (D * p j)) = 0 := by
    have h0 : commOp (D * p i) (D * p j) = 0 := by
      dsimp [D, p]; rw [commOp_eq_zero_iff]; simp only [mul_assoc, ← mul_assoc (dunklMomOp g _),
        dunklMomOp_mul_eulerShiftOp]
      rw [commOp_eq_zero_iff.mp (commOp_dunklMomOp g i j)]
    rw [commOp_smul_left, commOp_smul_right, h0, smul_zero, smul_zero]
  have hcross (a b : Fin N) : commOp (Complex.I • (D * p a)) (x b * B) = (-Complex.I) •
      (x b * M * p a) + D * exchangeMatOp g a b * B + (γ : ℂ) • (D * (x b * (x a *
      radPowOp N (-3)))) := by
    have hDxB : commOp D (x b * B) = -(x b * M) := by
      dsimp [D, x, B, M]; rw [commOp_mul_right, commOp_eulerShiftOp_eq, commOp_eulerOp_coordOp,
        commOp_eulerShiftOp_shiftHamOp, shiftHamOp]
      simp only [mul_sub, mul_add, mul_smul_comm]; module
    dsimp [D, p, x, B, M] at hDxB ⊢; rw [commOp_smul_left, commOp_mul_left, hDxB,
      commOp_mul_right, commOp_dunklMomOp_coordOp, commOp_dunklMomOp_shiftHamOp]
    simp only [mul_add, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul, smul_add, smul_neg,
      smul_smul, ← mul_assoc Complex.I, Complex.I_mul_I, ← mul_assoc (coordOp b)]; module
  have hLpi : dunklAngMomOp g i j * M = x i * M * p j - x j * M * p i := by
    dsimp [M, x, p]; rw [dunklAngMomOp_def, sub_mul, mul_assoc, mul_assoc,
      ← commOp_eq_zero_iff.mp (commOp_momSqOp_dunklMomOp g j),
      ← commOp_eq_zero_iff.mp (commOp_momSqOp_dunklMomOp g i), ← mul_assoc, ← mul_assoc]
  rw [lrlVecOp_eq_aux, lrlVecOp_eq_aux]; change commOp (x i * B + Complex.I • (D * p i)) _ = _
  rw [commOp_add_left, commOp_add_right, commOp_add_right, h1, h2, add_zero,
    commOp_antisymm (x i * B), hcross j i, hcross i j]; dsimp [x]; rw [exchangeMatOp_symm g i j,
    show coordOp j * (coordOp i * radPowOp N (-3)) = coordOp i * (coordOp j * radPowOp N (-3)) by
      rw [← mul_assoc, ← mul_assoc, commOp_eq_zero_iff.mp (coordOp_comm j i)]]
  trans (-Complex.I) • (dunklAngMomOp g i j * ((2 : ℂ) • B - M))
  · rw [mul_sub, mul_smul_comm, hLpi]; module
  · dsimp [B, M]; rw [show (2 : ℂ) • shiftHamOp N g γ - momSqOp N g = (2 : ℂ) •
      coulombHam N g γ by rw [coulombHam_def, shiftHamOp]; module, mul_smul_comm, smul_smul,
      show (-Complex.I) * 2 = -2 * Complex.I by ring,
      commOp_eq_zero_iff.mp (commOp_coulombHam_dunklAngMomOp g γ i j)]

/-- Crossing relation `L_{ij} A^γ_k + L_{jk} A^γ_i + L_{ki} A^γ_j = 0` (`\eqref{crosLA}`). -/
theorem dunklAngMomOp_lrlVecOp_crossing {N : ℕ} (g γ : ℝ) (i j k : Fin N) :
    dunklAngMomOp g i j * lrlVecOp g γ k + dunklAngMomOp g j k * lrlVecOp g γ i +
      dunklAngMomOp g k i * lrlVecOp g γ j = 0 := by
  have hD (a b : Fin N) : dunklAngMomOp g a b * eulerShiftOp N = eulerShiftOp N *
      dunklAngMomOp g a b := (commOp_eq_zero_iff.mp
    (by rw [commOp_eulerShiftOp_eq]; exact commOp_eulerOp_dunklAngMomOp g a b)).symm
  trans (dunklAngMomOp g i j * coordOp k + dunklAngMomOp g j k * coordOp i + dunklAngMomOp g k i *
      coordOp j) * shiftHamOp N g γ + Complex.I • (eulerShiftOp N * (dunklAngMomOp g i j *
      dunklMomOp g k + dunklAngMomOp g j k * dunklMomOp g i + dunklAngMomOp g k i *
      dunklMomOp g j))
  · simp only [lrlVecOp_eq_aux, mul_add, mul_smul_comm, ← mul_assoc, hD, add_mul]; module
  · rw [dunklAngMomOp_crossing_coordOp, dunklAngMomOp_crossing_dunklMomOp, zero_mul, mul_zero,
      smul_zero, add_zero]

private theorem momSqOp_mul_radSq (N : ℕ) (g : ℝ) : momSqOp N g * (radOp N * radOp N) =
    radOp N * radOp N * momSqOp N g - (2 : ℂ) • 1 - (4 : ℂ) • eulerShiftOp N := by
  have h := commOp_momSqOp_radPowOp N g 2
  rw [show radPowOp N 2 = radOp N * radOp N by rw [radOp_eq_radPowOp_one, radPowOp_mul]; norm_num,
    commOp_def, show ((2 : ℝ) : ℂ) = 2 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num, radPowOp_zero, ← radOp_eq_radPowOp_one,
    radOp_mul_radMomOp, smul_smul, show (2 * Complex.I * 2) * (-Complex.I) = 4 by
      rw [mul_neg, mul_comm (2 * Complex.I), mul_assoc, mul_assoc, Complex.I_mul_I]; ring] at h
  rw [sub_eq_iff_eq_add.mp h, eulerShiftOp]; module
private theorem momSqOp_mul_eulerShiftOp (N : ℕ) (g : ℝ) :
    momSqOp N g * eulerShiftOp N = (eulerShiftOp N + (2 : ℂ) • 1) * momSqOp N g := by
  rw [mul_eq_swap_sub_commOp (eulerShiftOp N), commOp_eulerShiftOp_eq, commOp_eulerOp_momSqOp,
    add_mul, smul_mul_assoc, one_mul]; module
private theorem radInvOp_mul_eulerShiftOp (N : ℕ) :
    radInvOp N * eulerShiftOp N = (eulerShiftOp N + 1) * radInvOp N := by
  rw [mul_eq_swap_sub_commOp (eulerShiftOp N), commOp_eulerShiftOp_eq, commOp_eulerOp_radInvOp,
    add_mul, one_mul]; noncomm_ring

/-- Squared LRL vector identity `(A^γ)^2 = γ^2 + 2 H_γ (H_Ω - S + (N-1)^2 / 4)`
(`\eqref{Agamma-sq}`, `dynCoul-archiv-final.tex:336`). -/
theorem lrlVecSqOp_eq (N : ℕ) (g γ : ℝ) : lrlVecSqOp N g γ = (γ ^ 2 : ℂ) • 1 + (2 : ℂ) •
    (coulombHam N g γ * (angHamOp N g - exchangeSumOp N g + ((((N : ℂ) - 1) ^ 2) / 4) • 1)) := by
  let x := coordOp (N := N); let p := dunklMomOp (N := N) g; let D := eulerShiftOp N
  let B := shiftHamOp N g γ; let S := exchangeSumOp N g; let M := momSqOp N g
  let R := radOp N; let Ri := radInvOp N
  let Ep := D + S - (((N : ℂ) - 1) / 2) • 1; let Em := D - S + (((N : ℂ) + 1) / 2) • 1
  have hsum_xC : (∑ i : Fin N, x i * p i) = (-Complex.I) • Ep := by
    dsimp [x, p, Ep, D, S]; rw [sum_coordOp_mul_dunklMomOp, eulerShiftOp]; congr 1; module
  have hsum_px : (∑ i : Fin N, p i * x i) = (-Complex.I) • Em := by
    dsimp [p, x, Em, D, S]; rw [sum_dunklMomOp_mul_coordOp, eulerShiftOp]; congr 1; module
  have ht1 : (∑ i : Fin N, x i * B * (x i * B)) = R * R * (B * B) - (2 : ℂ) • (Ep * B) := by
    simp_rw [show ∀ i : Fin N, x i * B * (x i * B) = x i * x i * (B * B) + (-2 * Complex.I) •
        (x i * p i * B) by
      intro i; dsimp [B, x, p]; rw [mul_assoc (coordOp i), ← mul_assoc (shiftHamOp N g γ),
        mul_eq_swap_sub_commOp (coordOp i), commOp_antisymm (coordOp i),
        commOp_shiftHamOp_coordOp, sub_neg_eq_add]
      simp only [add_mul, smul_mul_assoc, mul_add, mul_smul_comm, mul_assoc],
      Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul, show ∑ i : Fin N, x i * x i =
        R * R by dsimp [x, R]; rw [← radOp_sq_eq_sum_coordOp_sq], hsum_xC, smul_mul_assoc,
      smul_smul, show (-2 * Complex.I) * (-Complex.I) = -2 by
        rw [mul_neg, mul_assoc (-2 : ℂ), Complex.I_mul_I]; ring]; module
  have ht3 : (∑ i : Fin N, (Complex.I • (D * p i)) * (Complex.I • (D * p i))) =
      -(D * (D + 1) * M) := by
    simp_rw [show ∀ i : Fin N, (Complex.I • (D * p i)) * (Complex.I • (D * p i)) =
        -(D * (D + 1) * (p i * p i)) by intro i; dsimp [D, p]; rw [smul_mul_assoc, mul_smul_comm,
        smul_smul, Complex.I_mul_I, neg_one_smul, mul_assoc (eulerShiftOp N), ← mul_assoc
        (dunklMomOp g i), dunklMomOp_mul_eulerShiftOp]; noncomm_ring, Finset.sum_neg_distrib,
      ← Finset.mul_sum]; dsimp [p, M]; rw [← momSqOp_def]
  have ht2a : Complex.I • (∑ i : Fin N, x i * B * (D * p i)) = D * (Ep * B) + Ep * M - (γ : ℂ) •
      (D * Ri) := by
    have hxD (i : Fin N) : x i * (D + 1) = D * x i := by
      dsimp [x, D]; rw [mul_add, mul_one, mul_eq_swap_sub_commOp D, commOp_eulerShiftOp_eq,
        commOp_eulerOp_coordOp]; module
    have hDB : B * D = (D + 1) * B + M := by
      dsimp [B, D, M]; rw [mul_eq_swap_sub_commOp D, commOp_eulerShiftOp_shiftHamOp, shiftHamOp,
        add_mul, one_mul]; module
    have hsp (i : Fin N) : x i * B * (D * p i) = D * (x i * (B * p i)) + x i * p i * M := by
      rw [mul_assoc (x i), ← mul_assoc B, hDB, add_mul, mul_add, mul_assoc (D + 1) B (p i),
        ← mul_assoc (x i) (D + 1), hxD i]; dsimp [x, M, p]
      rw [commOp_eq_zero_iff.mp (commOp_momSqOp_dunklMomOp g i)]; noncomm_ring
    have hs1 : Complex.I • (∑ i : Fin N, x i * (B * p i)) = Ep * B - (γ : ℂ) • Ri := by
      simp_rw [show ∀ i : Fin N, x i * (B * p i) = x i * p i * B + (Complex.I * (γ : ℂ)) •
          (x i * x i * radPowOp N (-3)) by
        intro i; dsimp [x, B, p]; rw [mul_eq_swap_sub_commOp (dunklMomOp g i),
          commOp_dunklMomOp_shiftHamOp, mul_sub, mul_smul_comm, mul_assoc (coordOp i) (coordOp i),
          ← mul_assoc (coordOp i) (dunklMomOp g i)]; module, Finset.sum_add_distrib,
        ← Finset.smul_sum, ← Finset.sum_mul, hsum_xC, smul_mul_assoc, smul_add, smul_smul,
        mul_neg, ← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
      dsimp [x, R, Ri]; rw [← radOp_sq_eq_sum_coordOp_sq, radSq_mul_radPow_neg_three]; module
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [smul_add, ← mul_smul_comm Complex.I D, hs1, hsum_xC]; simp only [mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]; module
  have ht2b : Complex.I • (∑ i : Fin N, D * p i * (x i * B)) = D * Em * B := by
    simp_rw [show ∀ i : Fin N, D * p i * (x i * B) = D * (p i * x i) * B by intro; noncomm_ring,
      ← Finset.sum_mul, ← Finset.mul_sum, hsum_px, mul_smul_comm, smul_mul_assoc, smul_smul,
      mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hsum_all : lrlVecSqOp N g γ = R * R * (B * B) + ((2 : ℂ) • (D * D) - D - (2 : ℂ) • S +
      ((N : ℂ) - 1) • 1) * B + (-(D * D) + S - (((N : ℂ) - 1) / 2) • 1) * M -
      (γ : ℂ) • (D * Ri) := by
    rw [lrlVecSqOp_def]; simp_rw [show ∀ i : Fin N, lrlVecOp g γ i * lrlVecOp g γ i = x i * B *
        (x i * B) + Complex.I • (x i * B * (D * p i)) + Complex.I • (D * p i * (x i * B)) +
        (Complex.I • (D * p i)) * (Complex.I • (D * p i)) by
      intro i; dsimp [x, B, D, p]; rw [lrlVecOp_eq_aux, add_mul, mul_add, mul_add, mul_smul_comm,
        smul_mul_assoc]; noncomm_ring, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [ht1, ht2a, ht2b, ht3]; dsimp [Ep, Em]; simp only [add_mul, sub_mul, mul_add, mul_sub,
      neg_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc]; module
  have hB2 : R * R * (B * B) = R * R * (M * M) - (2 * γ : ℂ) • (R * M + D * Ri) +
      (γ ^ 2 : ℂ) • 1 := by
    have hrm : R * R * (M * Ri) = R * M + (2 : ℂ) • (D * Ri) := by
      dsimp [R, M, Ri, D]; rw [mul_eq_swap_sub_commOp (radInvOp N) (momSqOp N g), commOp_antisymm,
        commOp_momSqOp_radInvOp_eulerShift, sub_neg_eq_add, mul_add, ← mul_assoc (radOp N *
          radOp N) (radInvOp N), mul_assoc (radOp N) (radOp N) (radInvOp N), radOp_mul_radInvOp,
        mul_one, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (radOp N * radOp N),
        radSq_mul_radPow_neg_three, radInvOp_mul_eulerShiftOp, add_mul, one_mul]; module
    dsimp [B, R, M, Ri]; rw [shiftHamOp]; simp only [sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, smul_sub]
    rw [← mul_assoc (R * R) Ri M, mul_assoc R R Ri, radOp_mul_radInvOp, mul_one, show R * R *
      (Ri * Ri) = 1 by rw [← mul_assoc, mul_assoc R, radOp_mul_radInvOp, mul_one,
        radOp_mul_radInvOp], hrm, smul_smul, show (γ : ℂ) * (γ : ℂ) = (γ ^ 2 : ℂ) by ring]; module
  let K' : Op N := R * R * M + D * D - D - S + (((N : ℂ) - 1) / 2) • 1
  have hHO : angHamOp N g - S + ((((N : ℂ) - 1) ^ 2) / 4) • 1 = K' := by
    rw [angHamOp_eq_radSq_momSq_add_euler]; dsimp [K', D, R, M, S]; rw [eulerShiftOp]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have hm_K : M * K' = R * R * (M * M) + (D * D - D - S + (((N : ℂ) - 1) / 2) • 1) * M := by
    dsimp [K', M, R, D, S]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    rw [← mul_assoc M (R * R), momSqOp_mul_radSq, ← mul_assoc M D, momSqOp_mul_eulerShiftOp,
      mul_assoc _ M D, momSqOp_mul_eulerShiftOp, ← commOp_eq_zero_iff.mp
      (commOp_exchangeSumOp_momSqOp N g)]
    simp only [add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
    module
  have hr_K : Ri * K' = R * M + (D * D + D - S + (((N : ℂ) - 1) / 2) • 1) * Ri := by
    dsimp [K', Ri, R, M, D, S]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    rw [← mul_assoc Ri (R * R), ← mul_assoc Ri R, radInvOp_mul_radOp, one_mul, ← mul_assoc Ri D,
      radInvOp_mul_eulerShiftOp, mul_assoc _ Ri D, radInvOp_mul_eulerShiftOp,
      ← commOp_eq_zero_iff.mp (commOp_exchangeSumOp_radInvOp N g)]
    simp only [add_mul, sub_mul, mul_add, smul_mul_assoc, one_mul, mul_assoc]; module
  rw [hsum_all, hB2]; dsimp [B]; rw [shiftHamOp, hHO, coulombHam_def,
    show (2 : ℂ) • (((1 / 2 : ℂ) • M - (γ : ℂ) • Ri) * K') = M * K' - (2 * γ : ℂ) • (Ri * K')
      by rw [sub_mul, smul_sub, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]; norm_num,
    hm_K, hr_K]; simp only [add_mul, sub_mul, mul_sub, neg_mul, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; module

/-! ### `(N + 1)`-Dimensional Extension `\tilde L_{ab}`, `\tilde S_{ab}`, `\tilde H_Ω` -/

/-- Extended exchange matrix `\tilde S_{ab}` on `Fin (N + 1)` (`\eqref{tLij}`). -/
noncomputable def extExchangeMatOp (N : ℕ) (g : ℝ) (a b : Fin (N + 1)) : Op N := Fin.lastCases
  (Fin.lastCases 1 (fun _ ↦ 0) b) (fun i ↦ Fin.lastCases 0 (fun j ↦ exchangeMatOp g i j) b) a
theorem extExchangeMatOp_def (N : ℕ) (g : ℝ) (a b : Fin (N + 1)) : extExchangeMatOp N g a b =
    Fin.lastCases (Fin.lastCases 1 (fun _ ↦ 0) b)
      (fun i ↦ Fin.lastCases 0 (fun j ↦ exchangeMatOp g i j) b) a := by rw [extExchangeMatOp]
@[simp] theorem extExchangeMatOp_castSucc_castSucc {N : ℕ} (g : ℝ) (i j : Fin N) :
    extExchangeMatOp N g i.castSucc j.castSucc = exchangeMatOp g i j := by
  rw [extExchangeMatOp_def]; simp
@[simp] theorem extExchangeMatOp_castSucc_last {N : ℕ} (g : ℝ) (i : Fin N) :
    extExchangeMatOp N g i.castSucc (Fin.last N) = 0 := by rw [extExchangeMatOp_def]; simp
@[simp] theorem extExchangeMatOp_last_castSucc {N : ℕ} (g : ℝ) (j : Fin N) :
    extExchangeMatOp N g (Fin.last N) j.castSucc = 0 := by rw [extExchangeMatOp_def]; simp
@[simp] theorem extExchangeMatOp_last_last (N : ℕ) (g : ℝ) : extExchangeMatOp N g (Fin.last N)
    (Fin.last N) = 1 := by rw [extExchangeMatOp_def]; simp
theorem extExchangeMatOp_symm (N : ℕ) (g : ℝ) (a b : Fin (N + 1)) : extExchangeMatOp N g a b =
    extExchangeMatOp N g b a := by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [exchangeMatOp_symm]

/-- Extended angular momentum `\tilde L_{ab}` at energy `E` (`\eqref{tLij}`). -/
noncomputable def extAngMomOp (N : ℕ) (g γ E : ℝ) (a b : Fin (N + 1)) : Op N := Fin.lastCases
  (Fin.lastCases 0 (fun j ↦ -(((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) • lrlVecOp g γ j)) b)
  (fun i ↦ Fin.lastCases (((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) • lrlVecOp g γ i)
    (fun j ↦ dunklAngMomOp g i j) b) a
theorem extAngMomOp_def (N : ℕ) (g γ E : ℝ) (a b : Fin (N + 1)) : extAngMomOp N g γ E a b =
    Fin.lastCases (Fin.lastCases 0 (fun j ↦ -(((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) •
      lrlVecOp g γ j)) b) (fun i ↦ Fin.lastCases (((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) •
      lrlVecOp g γ i) (fun j ↦ dunklAngMomOp g i j) b) a := by rw [extAngMomOp]
@[simp] theorem extAngMomOp_castSucc_castSucc {N : ℕ} (g γ E : ℝ) (i j : Fin N) : extAngMomOp
    N g γ E i.castSucc j.castSucc = dunklAngMomOp g i j := by rw [extAngMomOp_def]; simp
@[simp] theorem extAngMomOp_castSucc_last {N : ℕ} (g γ E : ℝ) (i : Fin N) : extAngMomOp N g γ E
    i.castSucc (Fin.last N) = ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) • lrlVecOp g γ i := by
  rw [extAngMomOp_def]; simp
@[simp] theorem extAngMomOp_last_castSucc {N : ℕ} (g γ E : ℝ) (j : Fin N) : extAngMomOp N g γ E
    (Fin.last N) j.castSucc = -(((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) • lrlVecOp g γ j) := by
  rw [extAngMomOp_def]; simp
theorem extAngMomOp_last_last (N : ℕ) (g γ E : ℝ) : extAngMomOp N g γ E (Fin.last N)
    (Fin.last N) = 0 := by rw [extAngMomOp_def]; simp
theorem extAngMomOp_antisymm (N : ℕ) (g γ E : ℝ) (a b : Fin (N + 1)) : extAngMomOp N g γ E b a =
    -extAngMomOp N g γ E a b := by
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    first | (simp [extAngMomOp_last_last]; done) |
    rw [extAngMomOp_castSucc_castSucc, extAngMomOp_castSucc_castSucc, dunklAngMomOp_antisymm]
@[simp] theorem extAngMomOp_self (N : ℕ) (g γ E : ℝ) (a : Fin (N + 1)) :
    extAngMomOp N g γ E a a = 0 := by
  induction a using Fin.lastCases <;> simp [extAngMomOp_last_last]

/-- Extended squared angular momentum `\tilde L^2 = ∑_{a<b} \tilde L_{ab}^2`. -/
noncomputable def extAngMomSqOp (N : ℕ) (g γ E : ℝ) : Op N := ∑ a : Fin (N + 1), ∑ b ∈
  Finset.univ.filter (fun b : Fin (N + 1) ↦ a < b),
    extAngMomOp N g γ E a b * extAngMomOp N g γ E a b
theorem extAngMomSqOp_def (N : ℕ) (g γ E : ℝ) : extAngMomSqOp N g γ E = ∑ a : Fin (N + 1),
    ∑ b ∈ Finset.univ.filter (fun b : Fin (N + 1) ↦ a < b),
      extAngMomOp N g γ E a b * extAngMomOp N g γ E a b := by rw [extAngMomSqOp]

/-- Extended angular Casimir `\tilde H_Ω = \tilde L^2 + S(S - N + 1)` (`\eqref{CsoN+1}`). -/
noncomputable def extAngHamOp (N : ℕ) (g γ E : ℝ) : Op N := extAngMomSqOp N g γ E +
  exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) - 1) • 1)
theorem extAngHamOp_def (N : ℕ) (g γ E : ℝ) : extAngHamOp N g γ E = extAngMomSqOp N g γ E +
    exchangeSumOp N g * (exchangeSumOp N g - ((N : ℂ) - 1) • 1) := by rw [extAngHamOp]

private theorem invSqrtNegTwoE_sq_mul {E : ℝ} (hE : E < 0) :
    ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) ^ 2 * (E : ℂ) = -(1 / 2 : ℂ) := by
  push_cast; rw [one_div, inv_pow, show (Real.sqrt (-2 * E) : ℂ) ^ 2 = -2 * (E : ℂ) by
    exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -2 * E)]
  field_simp [Complex.ofReal_ne_zero.mpr hE.ne]

private theorem commOp_scLrl_apply {N : ℕ} {g γ E : ℝ} (hE : E < 0) {f : RegFun N}
    (hcoul : coulombHam N g γ f = (E : ℂ) • f) (i k : Fin N) : commOp (((1 / Real.sqrt
      (-2 * E) : ℝ) : ℂ) • lrlVecOp g γ i) (((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) •
      lrlVecOp g γ k) f = (Complex.I • dunklAngMomOp g i k) f := by
  set sc : ℂ := ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ)
  rw [commOp_smul_left, commOp_smul_right, commOp_lrlVecOp, smul_smul, smul_smul,
    LinearMap.smul_apply, commOp_eq_zero_iff.mp (commOp_coulombHam_dunklAngMomOp g γ i k),
    mul_apply_eq_comp, hcoul, map_smul, smul_smul, ← sq sc, show sc ^ 2 * (-2 * Complex.I) *
    (E : ℂ) = (sc ^ 2 * (E : ℂ)) * (-2 * Complex.I) by ring, invSqrtNegTwoE_sq_mul hE]
  congr 1; ring

/-- Extended `\mathcal{H}_g so(N+1)` commutator on an energy-`E` (`E < 0`) eigenstate
(`\eqref{comLLt}`, `dynCoul-archiv-final.tex:368-369`). -/
theorem commOp_extAngMomOp_apply {N : ℕ} {g γ E : ℝ} (hE : E < 0) {f : RegFun N}
    (hcoul : coulombHam N g γ f = (E : ℂ) • f) (a b c d : Fin (N + 1)) :
    commOp (extAngMomOp N g γ E a b) (extAngMomOp N g γ E c d) f = (Complex.I •
      (extAngMomOp N g γ E a c * extExchangeMatOp N g d b + extAngMomOp N g γ E b d *
        extExchangeMatOp N g c a - extAngMomOp N g γ E a d * extExchangeMatOp N g c b -
        extAngMomOp N g γ E b c * extExchangeMatOp N g d a)) f := by
  have hbase (c : ℂ) (i j k : Fin N) : commOp (dunklAngMomOp g i j) (c • lrlVecOp g γ k) =
      Complex.I • ((c • lrlVecOp g γ j) * exchangeMatOp g k i - (c • lrlVecOp g γ i) *
        exchangeMatOp g k j) := by
    rw [commOp_smul_right, commOp_dunklAngMomOp_lrlVecOp, exchangeMatOp_symm g k i,
      exchangeMatOp_symm g k j, smul_mul_assoc, smul_mul_assoc]; module
  have hbase' (c : ℂ) (i j k : Fin N) : commOp (c • lrlVecOp g γ i) (dunklAngMomOp g j k) =
      Complex.I • ((c • lrlVecOp g γ j) * exchangeMatOp g k i - (c • lrlVecOp g γ k) *
        exchangeMatOp g j i) := by
    rw [commOp_antisymm, commOp_smul_right, commOp_dunklAngMomOp_lrlVecOp, smul_mul_assoc,
      smul_mul_assoc]; module
  have hpair := commOp_scLrl_apply hE hcoul
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    induction c using Fin.lastCases <;> induction d using Fin.lastCases <;>
    simp only [extAngMomOp_last_last, extAngMomOp_last_castSucc, extAngMomOp_castSucc_last,
      extAngMomOp_castSucc_castSucc, extExchangeMatOp_last_last, extExchangeMatOp_last_castSucc,
      extExchangeMatOp_castSucc_last, extExchangeMatOp_castSucc_castSucc, mul_zero, zero_mul,
      sub_zero, zero_sub, add_zero, zero_add, mul_one] <;> try (simp; done)
  · rw [commOp_neg_left, commOp_neg_right, neg_neg, hpair]
  · rw [commOp_neg_left, LinearMap.neg_apply, hpair, smul_neg, LinearMap.neg_apply,
      dunklAngMomOp_antisymm]
  · rw [commOp_neg_left, hbase']; simp only [neg_mul]; congr 1; module
  · rw [commOp_neg_right, LinearMap.neg_apply, hpair, smul_neg, LinearMap.neg_apply,
      dunklAngMomOp_antisymm]
  · exact hpair _ _
  · rw [hbase']; simp only [neg_mul]; congr 1; module
  · rw [commOp_neg_right, hbase]; congr 1; module
  · rw [hbase]
  · rw [commOp_dunklAngMomOp]

/-- Repaired `(N + 1)`-dimensional crossing identity on an energy-`E` (`E < 0`) eigenstate
(`\eqref{crosLLt}`, `dynCoul-archiv-final.tex:372-373`, repaired with `+i \tilde S_{cd}`). -/
theorem extAngMomOp_crossing_apply {N : ℕ} {g γ E : ℝ} (hE : E < 0) {f : RegFun N}
    (hcoul : coulombHam N g γ f = (E : ℂ) • f) (a b c d : Fin (N + 1)) :
    (extAngMomOp N g γ E a b * (extAngMomOp N g γ E c d + Complex.I • extExchangeMatOp N g c d) +
      extAngMomOp N g γ E b c * (extAngMomOp N g γ E a d + Complex.I • extExchangeMatOp N g a d) +
      extAngMomOp N g γ E c a * (extAngMomOp N g γ E b d + Complex.I •
        extExchangeMatOp N g b d)) f = 0 := by
  have hmix (c : ℂ) (i j l : Fin N) : dunklAngMomOp g i j * (-(c • lrlVecOp g γ l)) +
      (c • lrlVecOp g γ j) * (dunklAngMomOp g i l + Complex.I • exchangeMatOp g i l) +
      (-(c • lrlVecOp g γ i)) * (dunklAngMomOp g j l + Complex.I • exchangeMatOp g j l) = 0 := by
    simp only [mul_neg, neg_mul, mul_add, mul_smul_comm, smul_mul_assoc, exchangeMatOp_symm g l j,
      mul_eq_swap_sub_commOp (dunklAngMomOp g _ l) (lrlVecOp g γ _), commOp_dunklAngMomOp_lrlVecOp,
      smul_sub, smul_neg, smul_smul, exchangeMatOp_symm g l i, exchangeMatOp_symm g i j]
    trans c • (-(dunklAngMomOp g i j * lrlVecOp g γ l + dunklAngMomOp g j l * lrlVecOp g γ i +
      dunklAngMomOp g l i * lrlVecOp g γ j))
    · rw [dunklAngMomOp_antisymm g i l, neg_mul]; module
    · rw [dunklAngMomOp_lrlVecOp_crossing, neg_zero, smul_zero]
  have hlp (c : ℂ) (hc : ∀ i j : Fin N, commOp (c • lrlVecOp g γ i) (c • lrlVecOp g γ j) f =
      (Complex.I • dunklAngMomOp g i j) f) (i j : Fin N) : (dunklAngMomOp g i j * (Complex.I • 1)
      + (c • lrlVecOp g γ j) * (c • lrlVecOp g γ i) + (-(c • lrlVecOp g γ i)) *
      (c • lrlVecOp g γ j)) f = 0 := by
    have h := hc i j; rw [commOp_def, LinearMap.sub_apply] at h; simp only [mul_smul_comm,
      neg_mul, mul_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      mul_apply_eq_comp] at h ⊢; rw [← h]; module
  have hpair := hlp _ (commOp_scLrl_apply hE hcoul)
  induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
    induction c using Fin.lastCases <;> induction d using Fin.lastCases <;>
    simp only [extAngMomOp_last_last, extAngMomOp_last_castSucc, extAngMomOp_castSucc_last,
      extAngMomOp_castSucc_castSucc, extExchangeMatOp_last_last, extExchangeMatOp_last_castSucc,
      extExchangeMatOp_castSucc_last, extExchangeMatOp_castSucc_castSucc, zero_add, add_zero,
      smul_zero, zero_mul] <;> try (simp; done)
  · rw [add_rotate, hpair]
  · rw [add_rotate, hmix, LinearMap.zero_apply]
  · rw [← add_rotate, hpair]
  · rw [← add_rotate, hmix, LinearMap.zero_apply]
  · exact hpair _ _
  · rw [hmix, LinearMap.zero_apply]
  · rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add,
      dunklAngMomOp_lrlVecOp_crossing, smul_zero, LinearMap.zero_apply]
  · rw [dunklAngMomOp_crossing, LinearMap.zero_apply]

theorem extAngMomSqOp_eq (N : ℕ) (g γ E : ℝ) : extAngMomSqOp N g γ E =
    angMomSqOp N g + ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) ^ 2 • lrlVecSqOp N g γ := by
  rw [extAngMomSqOp_def, Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun b hb ↦
    absurd (Finset.mem_filter.mp hb).2 (Fin.not_lt.mpr (Fin.le_last b))), add_zero]
  have hrow (i : Fin N) : (∑ b ∈ Finset.univ.filter (fun b : Fin (N + 1) ↦ i.castSucc < b),
      extAngMomOp N g γ E i.castSucc b * extAngMomOp N g γ E i.castSucc b) = (∑ j ∈
        Finset.univ.filter (fun j : Fin N ↦ i < j), dunklAngMomOp g i j * dunklAngMomOp g i j) +
      ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ) ^ 2 • (lrlVecOp g γ i * lrlVecOp g γ i) := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, ite_eq_left_iff.mpr (fun h ↦
      absurd (Fin.castSucc_lt_last i) h), extAngMomOp_castSucc_last, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← sq]; simp [Finset.sum_filter]
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.smul_sum, ← angMomSqOp_def, ← lrlVecSqOp_def]

/-- Extended Casimir eigenvalue on an energy-`E` (`E < 0`) eigenstate (`\eqref{CsoN+1}`). -/
theorem extAngHamOp_apply_eq {N : ℕ} {g γ E : ℝ} (hE : E < 0) {f : RegFun N}
    (hcoul : coulombHam N g γ f = (E : ℂ) • f) : extAngHamOp N g γ E f =
      (-((γ : ℂ) ^ 2 / (2 * (E : ℂ))) - (((N : ℂ) - 1) ^ 2) / 4) • f := by
  let sc : ℂ := ((1 / Real.sqrt (-2 * E) : ℝ) : ℂ)
  let K : Op N := angHamOp N g - exchangeSumOp N g + ((((N : ℂ) - 1) ^ 2) / 4) • 1
  have hKc : coulombHam N g γ * K = K * coulombHam N g γ := commOp_eq_zero_iff.mp (by
    rw [commOp_add_right, commOp_sub_right, commOp_coulombHam_angHamOp, commOp_antisymm
      (coulombHam N g γ), commOp_exchangeSumOp_coulombHam, commOp_smul_right, commOp_one_right]
    simp)
  have hop : extAngHamOp N g γ E = K * ((1 : Op N) + (2 * sc ^ 2) • coulombHam N g γ) +
      (sc ^ 2 * (γ : ℂ) ^ 2 - (((N : ℂ) - 1) ^ 2) / 4) • 1 := by
    rw [extAngHamOp_def, extAngMomSqOp_eq, lrlVecSqOp_eq, smul_add, smul_smul, smul_smul, hKc,
      mul_add, mul_smul_comm, mul_one]; dsimp [K, sc]; rw [angHamOp_def]
    simp only [mul_sub, mul_smul_comm, mul_one]; push_cast; module
  have hzero : ((1 : Op N) + (2 * sc ^ 2) • coulombHam N g γ) f = 0 := by
    rw [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, hcoul, smul_smul, mul_assoc,
      invSqrtNegTwoE_sq_mul hE, show (2 : ℂ) * -(1 / 2) = -1 by norm_num, neg_one_smul,
      add_neg_cancel]
  have hsc_g : sc ^ 2 * (γ : ℂ) ^ 2 = -((γ : ℂ) ^ 2 / (2 * (E : ℂ))) := by
    have hEne : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne
    rw [show sc ^ 2 * (γ : ℂ) ^ 2 = (sc ^ 2 * (E : ℂ)) * ((γ : ℂ) ^ 2 / (E : ℂ)) by field_simp,
      invSqrtNegTwoE_sq_mul hE]; ring
  rw [hop, LinearMap.add_apply, mul_apply_eq_comp, hzero, map_zero, zero_add,
    LinearMap.smul_apply, one_apply_eq_self, hsc_g]

/-- Extended Casimir invariance `[\tilde H_Ω, \tilde L_{ab}] f = 0` on an energy-`E` (`E < 0`)
eigenstate (`\eqref{CsoN+1}`, `dynCoul-archiv-final.tex:385`). -/
theorem commOp_extAngHamOp_extAngMomOp_apply {N : ℕ} {g γ E : ℝ} (hE : E < 0) {f : RegFun N}
    (hcoul : coulombHam N g γ f = (E : ℂ) • f) (a b : Fin (N + 1)) :
    commOp (extAngHamOp N g γ E) (extAngMomOp N g γ E a b) f = 0 := by
  have hcomm : commOp (coulombHam N g γ) (extAngMomOp N g γ E a b) = 0 := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp only
      [extAngMomOp_last_last, extAngMomOp_last_castSucc, extAngMomOp_castSucc_last,
      extAngMomOp_castSucc_castSucc, commOp_neg_right, commOp_smul_right,
      commOp_coulombHam_lrlVecOp, commOp_coulombHam_dunklAngMomOp, smul_zero, neg_zero]
    rw [commOp_def, mul_zero, zero_mul, sub_self]
  have heig : coulombHam N g γ (extAngMomOp N g γ E a b f) =
      (E : ℂ) • (extAngMomOp N g γ E a b f) := by
    rw [← mul_apply_eq_comp, commOp_eq_zero_iff.mp hcomm, mul_apply_eq_comp, hcoul, map_smul]
  rw [commOp_apply, extAngHamOp_apply_eq hE hcoul, extAngHamOp_apply_eq hE heig, map_smul,
    sub_self]

/-- Repaired Hamiltonian--Casimir inversion formula (`\eqref{H-cas}`,
`dynCoul-archiv-final.tex:395`, repaired from `-2 / γ^2` to `-(γ^2 / 2)`). -/
theorem coulombHam_apply_eq_neg_half_gamma_sq_div {N : ℕ} {g γ E : ℝ} (hγ : γ ≠ 0) (hE : E < 0)
    {f : RegFun N} (hcoul : coulombHam N g γ f = (E : ℂ) • f) : coulombHam N g γ f = (-((γ : ℂ) ^ 2
      / 2) * ((-(γ : ℂ) ^ 2 / (2 * (E : ℂ)) - (((N : ℂ) - 1) ^ 2) / 4) + (((N : ℂ) - 1) ^ 2) /
      4)⁻¹) • f := by
  rw [hcoul]; congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hγ, Complex.ofReal_ne_zero.mpr hE.ne]; ring

theorem coulombHam_apply_eq_of_extAngHamOp_eig {N : ℕ} {g γ E : ℝ} (hγ : γ ≠ 0) (hE : E < 0)
    {f : RegFun N} (hf : f ≠ 0) (hcoul : coulombHam N g γ f = (E : ℂ) • f) {μ : ℂ}
    (hμ : extAngHamOp N g γ E f = μ • f) :
    coulombHam N g γ f = (-((γ : ℂ) ^ 2 / 2) / (μ + (((N : ℂ) - 1) ^ 2) / 4)) • f := by
  have heig := extAngHamOp_apply_eq hE hcoul; rw [hμ] at heig
  have hμeq : μ = -((γ : ℂ) ^ 2 / (2 * (E : ℂ))) - (((N : ℂ) - 1) ^ 2) / 4 := (smul_eq_zero.mp (by
    rw [sub_smul, heig, sub_self] : (μ - (-((γ : ℂ) ^ 2 / (2 * (E : ℂ))) - (((N : ℂ) - 1) ^ 2) /
      4)) • f = 0)).elim sub_eq_zero.mp (fun h ↦ absurd h hf)
  rw [hcoul, hμeq]; congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hγ, Complex.ofReal_ne_zero.mpr hE.ne]; ring

end

end Papers.arxiv_2603_21325
