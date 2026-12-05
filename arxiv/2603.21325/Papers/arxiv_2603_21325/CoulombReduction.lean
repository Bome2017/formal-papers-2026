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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Potential Expansion and Bosonic/Fermionic Reductions of `H_γ`

Expansion of the squared Dunkl momentum `π^2` and exchange Calogero--Coulomb Hamiltonian `H_γ`
into inverse-square interaction potentials with particle exchange (`\eqref{Hgamma}`), together
with reductions to the standard bosonic and fermionic Calogero--Coulomb Hamiltonians `\tilde H_γ`
(`\eqref{coul}`).

## Main declarations

- `momSqOp_eq_stdMomSqOp_add`: Expansion of `π^2` in terms of `p^2` and exchange potential.
- `coulombHam_eq_potential`: Potential form `H_γ = p^2/2 + ∑_{i<j} g(g - s_{ij})/(x_i-x_j)^2 - γ/r`.
- `coulombHam_apply_of_bosonic`, `coulombHam_apply_of_fermionic`: Reduction of `H_γ` to
  `\tilde H_γ` on symmetric and antisymmetric functions (`\eqref{coul}`).
- `coulombHam_free_limit`: Free-coupling limit `g = 0` (`dynCoul-archiv-final.tex:282`).

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 2.1 (`\eqref{coul}`, `\eqref{Hgamma}`).

## Formalization notes

None in Section 2.1.
-/

namespace Papers.arxiv_2603_21325

public section

private noncomputable def dunklTailOp {N : ℕ} (i : Fin N) : Op N :=
  ∑ j ∈ Finset.univ.erase i, invDiffOp i j * swapOp i j

private theorem dunklOp_eq_sub_tail {N : ℕ} (g : ℝ) (i : Fin N) :
    dunklOp g i = pderivOp i - (g : ℂ) • dunklTailOp i := by
  rw [dunklOp_def, dunklTailOp]

private theorem sum_pderiv_tail_anticomm (N : ℕ) :
    ∑ i : Fin N, (pderivOp i * dunklTailOp i + dunklTailOp i * pderivOp i) =
      (-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        invDiffOp i j * invDiffOp i j * swapOp i j := by
  let F : Fin N → Fin N → Op N := fun i j ↦
    pderivOp i * (invDiffOp i j * swapOp i j) + invDiffOp i j * swapOp i j * pderivOp i
  have hF_eval : ∀ i j : Fin N, i ≠ j →
      F i j = -(invDiffOp i j * invDiffOp i j * swapOp i j) +
        invDiffOp i j * (pderivOp i + pderivOp j) * swapOp i j := by
    intro i j hij
    dsimp [F]
    have hpd : pderivOp i * invDiffOp i j =
        invDiffOp i j * pderivOp i - invDiffOp i j * invDiffOp i j := by
      have hcomm := commOp_pderivOp_invDiffOp i i j
      rw [ite_eq_right hij, ite_eq_left rfl, commOp_def] at hcomm
      have h1 : pderivOp i * invDiffOp i j - invDiffOp i j * pderivOp i =
          -(invDiffOp i j * invDiffOp i j) := hcomm
      have h2 : pderivOp i * invDiffOp i j =
          (pderivOp i * invDiffOp i j - invDiffOp i j * pderivOp i) +
            invDiffOp i j * pderivOp i := by abel
      rw [h2, h1, neg_add_eq_sub, sub_eq_add_neg, add_comm]
    have hsw1 : swapOp i j * pderivOp j = pderivOp i * swapOp i j := by
      rw [swapOp_pderivOp, Equiv.swap_apply_right]
    have hsw2 : swapOp i j * pderivOp i = pderivOp j * swapOp i j := by
      rw [swapOp_pderivOp, Equiv.swap_apply_left]
    rw [← mul_assoc (pderivOp i), hpd, sub_mul]
    simp only [mul_assoc, hsw2, add_mul, mul_add]
    abel
  have hF_pair : ∀ i j : Fin N, i ≠ j →
      F i j + F j i = (-2 : ℂ) • (invDiffOp i j * invDiffOp i j * swapOp i j) := by
    intro i j hij
    rw [hF_eval i j hij, hF_eval j i hij.symm, invDiffOp_swap_indices j i,
      swapOp_comm j i, neg_mul, mul_neg, neg_neg, neg_mul, neg_mul, add_comm (pderivOp j)]
    rw [show -(invDiffOp i j * invDiffOp i j * swapOp i j) +
        invDiffOp i j * (pderivOp i + pderivOp j) * swapOp i j +
        (-(invDiffOp i j * invDiffOp i j * swapOp i j) +
          -(invDiffOp i j * (pderivOp i + pderivOp j) * swapOp i j)) =
        -(invDiffOp i j * invDiffOp i j * swapOp i j +
          invDiffOp i j * invDiffOp i j * swapOp i j) by abel,
      ← two_smul ℂ, ← neg_smul]
  have hsum_F : ∑ i : Fin N, (pderivOp i * dunklTailOp i + dunklTailOp i * pderivOp i) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dunklTailOp, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F j i := by
    have h1 : ∀ G : Fin N → Fin N → Op N,
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, G i j) =
          ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then G i j else 0) := by
      intro G
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [ne_comm]
    rw [h1 F, h1 (fun i j ↦ F j i), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i = j <;> simp [h, ne_comm]
  have hdouble : (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (F i j + F j i) := by
    rw [two_smul]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
  have hsymm_pair : ∀ i j : Fin N,
      (if i = j then (0 : Op N) else F i j + F j i) =
        (if j = i then (0 : Op N) else F j i + F i j) := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, add_comm]
  have hlt := sum_filter_lt_eq_half (fun i j ↦ if i = j then (0 : Op N) else F i j + F j i)
    hsymm_pair
  have hpair_erase : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (if i = j then (0 : Op N) else F i j + F j i) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (F i j + F j i) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
  have hpair_lt : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      (if i = j then (0 : Op N) else F i j + F j i) =
      (-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        invDiffOp i j * invDiffOp i j * swapOp i j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    rw [ite_eq_right hij, hF_pair i j hij]
  rw [hsum_F]
  refine smul_right_injective (Op N) (by norm_num : (2 : ℂ) ≠ 0) ?_
  calc (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j
      = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (F i j + F j i) := hdouble
    _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (if i = j then (0 : Op N) else F i j + F j i) := hpair_erase.symm
    _ = (2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          (if i = j then (0 : Op N) else F i j + F j i) := hlt.symm
    _ = (2 : ℂ) • ((-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          invDiffOp i j * invDiffOp i j * swapOp i j) := by rw [hpair_lt]

private theorem sum_dunklTailOp_sq (N : ℕ) :
    ∑ i : Fin N, dunklTailOp i * dunklTailOp i =
      (-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        invDiffOp i j * invDiffOp i j := by
  let T : Fin N → Fin N → Op N := fun i a ↦ invDiffOp i a * swapOp i a
  have hdiag : ∀ i a : Fin N, i ≠ a → T i a * T i a = -(invDiffOp i a * invDiffOp i a) := by
    intro i a hia
    dsimp [T]
    rw [mul_assoc (invDiffOp i a), ← mul_assoc (swapOp i a), swapOp_invDiffOp,
      Equiv.swap_apply_left, Equiv.swap_apply_right, invDiffOp_swap_indices a i]
    simp only [mul_neg, neg_mul, mul_assoc, swapOp_mul_self, mul_one]
  have hsplit : ∑ i : Fin N, dunklTailOp i * dunklTailOp i =
      (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, T i a * T i a) +
        (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          T i a * T i b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dunklTailOp, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
      Finset.mem_univ a⟩)]
  let S3 : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hoff_eq : (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
      T i a * T i b) = ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 := by
    have hrhs : ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 =
        ∑ i : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          if (i ≠ a ∧ i ≠ b ∧ a ≠ b) then T i a * T i b else 0 := by
      simp_rw [S3, Finset.sum_filter, ← Fintype.sum_prod_type']
    have hlhs : (∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        T i a * T i b) =
        ∑ i : Fin N, ∑ a : Fin N, ∑ b : Fin N,
          if (i ≠ a ∧ i ≠ b ∧ a ≠ b) then T i a * T i b else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∀ a : Fin N,
          (∑ b ∈ (Finset.univ.erase i).erase a, T i a * T i b) =
            ∑ b : Fin N, if (i ≠ b ∧ a ≠ b) then T i a * T i b else 0 := fun a ↦ by
        rw [← Finset.sum_filter]
        congr 1; ext b; simp [ne_comm, and_comm]
      have houter : (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            T i a * T i b) =
          ∑ a : Fin N, if i ≠ a then ∑ b : Fin N, if (i ≠ b ∧ a ≠ b) then T i a * T i b else 0
          else 0 := by
        calc (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a, T i a * T i b)
            = ∑ a ∈ Finset.univ.erase i,
                ∑ b : Fin N, if (i ≠ b ∧ a ≠ b) then T i a * T i b else 0 :=
                Finset.sum_congr rfl fun a _ ↦ hinner a
          _ = ∑ a : Fin N, if a ≠ i then
                ∑ b : Fin N, if (i ≠ b ∧ a ≠ b) then T i a * T i b else 0 else 0 := by
                rw [← Finset.sum_filter]
                congr 1; ext a; simp
          _ = ∑ a : Fin N, if i ≠ a then
                ∑ b : Fin N, if (i ≠ b ∧ a ≠ b) then T i a * T i b else 0 else 0 := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp [ne_comm]
      rw [houter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hia : i = a
      · subst hia; simp
      · simp only [hia, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
    rw [hlhs, hrhs]
  have hoff_zero : ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 = 0 := by
    let rotEquiv : Equiv (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) :=
      ⟨fun t ↦ (t.2.2, t.1, t.2.1), fun u ↦ (u.2.1, u.2.2, u.1),
       fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    have hrot_mem : ∀ t : Fin N × Fin N × Fin N, t ∈ S3 ↔ rotEquiv t ∈ S3 := by
      intro ⟨a, b, c⟩
      simp only [S3, rotEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hab, hac, hbc⟩; exact ⟨hac.symm, hbc.symm, hab⟩
      · intro ⟨hca, hcb, hab⟩; exact ⟨hab, hca.symm, hcb.symm⟩
    have h1 : ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 =
        ∑ t ∈ S3, T (rotEquiv t).1 (rotEquiv t).2.1 * T (rotEquiv t).1 (rotEquiv t).2.2 :=
      (Finset.sum_equiv rotEquiv hrot_mem fun _ _ ↦ rfl).symm
    have h2 : ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 =
        ∑ t ∈ S3, T (rotEquiv (rotEquiv t)).1 (rotEquiv (rotEquiv t)).2.1 *
          T (rotEquiv (rotEquiv t)).1 (rotEquiv (rotEquiv t)).2.2 := by
      conv_lhs => rw [h1]
      exact (Finset.sum_equiv rotEquiv hrot_mem fun _ _ ↦ rfl).symm
    have h3 : (3 : ℂ) • ∑ t ∈ S3, T t.1 t.2.1 * T t.1 t.2.2 =
        ∑ t ∈ S3, (T t.1 t.2.1 * T t.1 t.2.2 + T t.2.2 t.1 * T t.2.2 t.2.1 +
          T t.2.1 t.2.2 * T t.2.1 t.1) := by
      rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      conv_lhs => arg 1; arg 2; rw [h1]
      conv_lhs => arg 2; rw [h2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rfl
    have htrip : ∀ t ∈ S3,
        T t.1 t.2.1 * T t.1 t.2.2 + T t.2.2 t.1 * T t.2.2 t.2.1 +
          T t.2.1 t.2.2 * T t.2.1 t.1 = 0 := by
      intro ⟨i, a, b⟩ ht
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨hia, hib, hab⟩
      have expand : ∀ p q r : Fin N, p ≠ q → p ≠ r → q ≠ r →
          T p q * T p r =
            invDiffOp p q * invDiffOp q r * permOp (Equiv.swap p q * Equiv.swap p r) := by
        intro p q r hpq hpr hqr
        dsimp [T]
        rw [mul_assoc (invDiffOp p q), ← mul_assoc (swapOp p q), swapOp_invDiffOp,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
          swapOp_def, swapOp_def, mul_assoc, permOp_mul, ← mul_assoc]
      have hcy1 : Equiv.swap b i * Equiv.swap b a = Equiv.swap i a * Equiv.swap i b := by
        ext m
        by_cases h1 : m = i <;> by_cases h2 : m = a <;> by_cases h3 : m = b <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1, h2, h3, hia, hia.symm, hib,
            hib.symm, hab, hab.symm]
      have hcy2 : Equiv.swap a b * Equiv.swap a i = Equiv.swap i a * Equiv.swap i b := by
        ext m
        by_cases h1 : m = i <;> by_cases h2 : m = a <;> by_cases h3 : m = b <;>
          simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, h1, h2, h3, hia, hia.symm, hib,
            hib.symm, hab, hab.symm]
      rw [expand i a b hia hib hab, expand b i a hib.symm hab.symm hia,
        expand a b i hab hia.symm hib.symm, hcy1, hcy2]
      apply op_ext; intro f x hx
      have c1 : ((x i : ℂ) - (x a : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne ((mem_regDomain_iff.mp hx).2 i a hia))
      have c2 : ((x a : ℂ) - (x b : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne ((mem_regDomain_iff.mp hx).2 a b hab))
      have c3 : ((x b : ℂ) - (x i : ℂ)) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne ((mem_regDomain_iff.mp hx).2 b i hib.symm))
      simp only [LinearMap.add_apply, RegFun.extend_add, mul_apply_eq_comp, LinearMap.zero_apply,
        RegFun.extend_zero]
      simp only [invDiffOp_apply_of_mem hia _ hx, invDiffOp_apply_of_mem hab _ hx,
        invDiffOp_apply_of_mem hib.symm _ hx]
      push_cast
      field_simp
      ring
    refine smul_right_injective (Op N) (by norm_num : (3 : ℂ) ≠ 0) ?_
    dsimp only
    rw [h3, Finset.sum_eq_zero htrip, smul_zero]
  have hdiag_sum : ∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, T i a * T i a =
      (-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        invDiffOp i j * invDiffOp i j := by
    have hdiag_rewrite : ∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, T i a * T i a =
        -(∑ i : Fin N, ∑ a ∈ Finset.univ.erase i, invDiffOp i a * invDiffOp i a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact hdiag i a (Finset.mem_erase.mp ha).1.symm
    have hsymm_sq : ∀ i j : Fin N,
        invDiffOp (N := N) i j * invDiffOp i j = invDiffOp j i * invDiffOp j i := by
      intro i j
      rw [invDiffOp_swap_indices j i, neg_mul, mul_neg, neg_neg]
    rw [hdiag_rewrite, ← sum_filter_lt_eq_half (fun i j ↦ invDiffOp (N := N) i j * invDiffOp i j)
      hsymm_sq, ← neg_smul]
  rw [hsplit, hoff_eq, hoff_zero, add_zero, hdiag_sum]

/-- Potential expansion of `π^2` (`\eqref{Hgamma}`, `dynCoul-archiv-final.tex:218`). -/
theorem momSqOp_eq_stdMomSqOp_add (N : ℕ) (g : ℝ) :
    momSqOp N g = stdMomSqOp N +
      (2 * (g : ℂ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        ((g : ℂ) • (1 : Op N) - swapOp i j) * (invDiffOp i j * invDiffOp i j) := by
  rw [momSqOp_eq_neg_sum_dunklOp_sq, stdMomSqOp_eq_neg_laplacianOp, laplacianOp_def]
  have hsum : ∑ i : Fin N, dunklOp g i * dunklOp g i =
      ∑ i : Fin N, pderivOp i * pderivOp i -
        (g : ℂ) • ∑ i : Fin N, (pderivOp i * dunklTailOp i + dunklTailOp i * pderivOp i) +
        ((g : ℂ) * (g : ℂ)) • ∑ i : Fin N, dunklTailOp i * dunklTailOp i := by
    have hexp : ∀ i : Fin N, dunklOp g i * dunklOp g i =
        pderivOp i * pderivOp i -
          (g : ℂ) • (pderivOp i * dunklTailOp i + dunklTailOp i * pderivOp i) +
          ((g : ℂ) * (g : ℂ)) • (dunklTailOp i * dunklTailOp i) := fun i ↦ by
      rw [dunklOp_eq_sub_tail, mul_sub, sub_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
      abel
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.smul_sum]
  rw [hsum, sum_pderiv_tail_anticomm, sum_dunklTailOp_sq]
  have hpot : -(∑ i : Fin N, pderivOp i * pderivOp i -
        (g : ℂ) • ((-2 : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          invDiffOp i j * invDiffOp i j * swapOp i j) +
        ((g : ℂ) * (g : ℂ)) • ((-2 : ℂ) • ∑ i : Fin N,
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          invDiffOp i j * invDiffOp i j)) =
      -(∑ i : Fin N, pderivOp i * pderivOp i) +
        (2 * (g : ℂ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          ((g : ℂ) • (1 : Op N) - swapOp i j) * (invDiffOp i j * invDiffOp i j) := by
    have hrhs : (2 * (g : ℂ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          ((g : ℂ) • (1 : Op N) - swapOp i j) * (invDiffOp i j * invDiffOp i j) =
        ((2 * (g : ℂ) * (g : ℂ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          invDiffOp i j * invDiffOp i j) -
        ((2 * (g : ℂ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
          invDiffOp i j * invDiffOp i j * swapOp i j) := by
      simp_rw [sub_mul, smul_mul_assoc, one_mul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum,
        smul_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsw : swapOp i j * (invDiffOp i j * invDiffOp i j) =
          invDiffOp i j * invDiffOp i j * swapOp i j := by
        rw [← mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
          mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
          invDiffOp_swap_indices j i]
        simp only [neg_mul, mul_neg, neg_neg, ← mul_assoc]
      rw [hsw]
    rw [hrhs]
    simp only [smul_smul, neg_add_rev, neg_sub]
    rw [show (g : ℂ) * -2 = -(2 * (g : ℂ)) by ring,
      show (g : ℂ) * (g : ℂ) * -2 = -(2 * (g : ℂ) * (g : ℂ)) by ring,
      neg_smul, neg_smul, neg_neg]
    abel
  exact hpot

/-- Potential expansion of the exchange Calogero--Coulomb Hamiltonian `H_γ`
(`\eqref{Hgamma}`, `dynCoul-archiv-final.tex:218`). -/
theorem coulombHam_eq_potential (N : ℕ) (g γ : ℝ) :
    coulombHam N g γ = (1 / 2 : ℂ) • stdMomSqOp N +
      (g : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        ((g : ℂ) • (1 : Op N) - swapOp i j) * (invDiffOp i j * invDiffOp i j) -
      (γ : ℂ) • radInvOp N := by
  rw [coulombHam_def, momSqOp_eq_stdMomSqOp_add, smul_add, smul_smul,
    show (1 / 2 : ℂ) * (2 * (g : ℂ)) = (g : ℂ) by ring]

/-- On symmetric (bosonic) wavefunctions `s_{ij} f = f`, `H_γ f = \tilde H_γ f` with `-`
sign (`\eqref{coul}`, `dynCoul-archiv-final.tex:228`). -/
theorem coulombHam_apply_of_bosonic {N : ℕ} (g γ : ℝ) {f : RegFun N}
    (hbos : ∀ i j : Fin N, i < j → swapOp i j f = f) :
    coulombHam N g γ f = stdCoulombHam N g γ 1 f := by
  rw [coulombHam_eq_potential, stdCoulombHam_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.smul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hcomm : swapOp i j * (invDiffOp i j * invDiffOp i j) =
      invDiffOp i j * invDiffOp i j * swapOp i j := by
    rw [← mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
      mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
      invDiffOp_swap_indices j i]
    simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
  rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  have hcomm2 : swapOp i j ((invDiffOp i j * invDiffOp i j) f) =
      (invDiffOp i j * invDiffOp i j) f := by
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hbos i j hij]
  rw [hcomm2, smul_sub, smul_smul, mul_sub (g : ℂ) (g : ℂ) 1, mul_one, sub_smul]

/-- On antisymmetric (fermionic) wavefunctions `s_{ij} f = -f`, `H_γ f = \tilde H_γ f` with `+`
sign (`\eqref{coul}`, `dynCoul-archiv-final.tex:228`). -/
theorem coulombHam_apply_of_fermionic {N : ℕ} (g γ : ℝ) {f : RegFun N}
    (hferm : ∀ i j : Fin N, i < j → swapOp i j f = -f) :
    coulombHam N g γ f = stdCoulombHam N g γ (-1) f := by
  rw [coulombHam_eq_potential, stdCoulombHam_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.smul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  have hcomm : swapOp i j * (invDiffOp i j * invDiffOp i j) =
      invDiffOp i j * invDiffOp i j * swapOp i j := by
    rw [← mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
      mul_assoc, swapOp_invDiffOp, Equiv.swap_apply_left, Equiv.swap_apply_right,
      invDiffOp_swap_indices j i]
    simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc]
  rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  have hcomm2 : swapOp i j ((invDiffOp i j * invDiffOp i j) f) =
      -((invDiffOp i j * invDiffOp i j) f) := by
    rw [← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, hferm i j hij, map_neg]
  rw [hcomm2, sub_neg_eq_add, smul_add, smul_smul, sub_neg_eq_add, mul_add (g : ℂ) (g : ℂ) 1,
    mul_one, add_smul]

theorem coulombHam_free_limit (N : ℕ) (γ : ℝ) :
    coulombHam N 0 γ = (1 / 2 : ℂ) • stdMomSqOp N - (γ : ℂ) • radInvOp N := by
  rw [coulombHam_eq_potential, Complex.ofReal_zero, zero_smul, add_zero]

end

end Papers.arxiv_2603_21325
