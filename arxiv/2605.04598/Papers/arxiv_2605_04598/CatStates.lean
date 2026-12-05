module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Berezowski, Artur Sowa, Jonas
   Fransson, "Two-site Bose-Hubbard hopping and Schrödinger cat states", arXiv:2605.04598 (v1),
   https://arxiv.org/abs/2605.04598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_04598.CoherentStates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Two-Site Schrödinger Cat States Induced by $\mathcal{H}^2$

This module formalizes Section VI ("Two-site cat states induced by the dynamics furnished by
$\mathcal{H}^2$") of Berezowski, Sowa, and Fransson, *"Two-site Bose-Hubbard hopping and
Schrödinger cat states"* (`arXiv:2605.04598v1`), using only standard Lean axioms.

We establish the normal-ordered expansions of $\mathcal{H}^2$ and $\hat{N}^2$ together with the
errata counterexamples to the printed sign errors in Section VI, construct the sector-level
unitary evolution $e^{i\mathcal{H}^2 t}$ and full Fock-space evolved coherent states
$|w, z, t\rangle$, prove their $2\pi$-periodicity and $\pi$-reflection properties, derive the
quarter-period Gauss phase identity and the Schrödinger cat state superposition at $t + \pi/2$,
and prove non-degeneracy of the resulting two-site cat states whenever $(w, z) \ne (0, 0)$.

## Main declarations

* `Papers.arxiv_2605_04598.hoppingH_sq_normal_order`,
  `Papers.arxiv_2605_04598.erratum_hoppingH_sq_counterexample`,
  `Papers.arxiv_2605_04598.dimerNumberOp_sq_normal_order`,
  `Papers.arxiv_2605_04598.erratum_dimerNumberOp_sq_counterexample`: normal-ordered expansions
  of $\mathcal{H}^2$ and $\hat{N}^2$ and counterexamples to the printed sign errors.
* `Papers.arxiv_2605_04598.evolvedSector`,
  `Papers.arxiv_2605_04598.hoppingSqExpSector`,
  `Papers.arxiv_2605_04598.hasDerivAt_toHilbert_hoppingSqExpSector`: sector-level unitary
  evolution solving the Schrödinger equation $\frac{d}{dt}\psi(t) = i\mathcal{H}^2\psi(t)$.
* `Papers.arxiv_2605_04598.evolvedCoherentState`,
  `Papers.arxiv_2605_04598.norm_evolvedCoherentState`,
  `Papers.arxiv_2605_04598.inner_normalizedEigenvec_evolvedCoherentState`: evolved coherent
  states in `FockHilbert`, unit normalization, and eigenbasis overlaps.
* `Papers.arxiv_2605_04598.cexp_eigenval_sq_mul_pi`,
  `Papers.arxiv_2605_04598.evolvedCoherentState_add_two_pi`,
  `Papers.arxiv_2605_04598.evolvedCoherentState_add_pi`: $2\pi$-periodicity and $\pi$-phase
  reflection.
* `Papers.arxiv_2605_04598.cexp_eigenval_sq_mul_pi_div_two`,
  `Papers.arxiv_2605_04598.cexp_sq_mul_pi_div_two_eq`,
  `Papers.arxiv_2605_04598.evolvedCoherentState_add_pi_div_two`,
  `Papers.arxiv_2605_04598.evolvedCoherentState_pi_div_two`,
  `Papers.arxiv_2605_04598.inner_coherentState_neg`,
  `Papers.arxiv_2605_04598.coherentState_ne_neg`: quarter-period cat-state formation and
  non-degeneracy of the superposed coherent states.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped Papers.arxiv_2605_04598 ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Normal-Ordered Expansions of $\mathcal{H}^2$ and $\hat{N}^2$ and Source Discrepancies -/

private lemma mul_apply_end (A B : Module.End ℂ FockCore) (v : FockCore) :
    (A * B) v = A (B v) := rfl

private lemma annihilOp_mul_createOp_self (p : ℕ) [Fact p.Prime] :
    annihilOp p * createOp p = createOp p * annihilOp p + 1 := by
  have h := annihilOp_createOp_commutator p p
  rw [ite_eq_left rfl] at h
  exact eq_add_of_sub_eq' h

private lemma annihilOp_mul_createOp_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) : annihilOp p * createOp q = createOp q * annihilOp p := by
  have h := annihilOp_createOp_commutator p q
  rw [ite_eq_right hpq] at h
  exact sub_eq_zero.mp h

private lemma numberOp_sq (p : ℕ) [Fact p.Prime] :
    numberOp p ^ 2 = createOp p ^ 2 * annihilOp p ^ 2 + numberOp p := by
  rw [sq, sq, sq, numberOp_def]
  calc
    createOp p * annihilOp p * (createOp p * annihilOp p)
        = createOp p * (annihilOp p * createOp p) * annihilOp p := by noncomm_ring
    _ = createOp p * (createOp p * annihilOp p + 1) * annihilOp p := by
        rw [annihilOp_mul_createOp_self p]
    _ = createOp p * createOp p * (annihilOp p * annihilOp p) + createOp p * annihilOp p := by
        noncomm_ring

private lemma numberOp_two_mul_three :
    numberOp 2 * numberOp 3 = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 := by
  rw [numberOp_def, numberOp_def]
  have h23 : annihilOp 2 * createOp 3 = createOp 3 * annihilOp 2 :=
    annihilOp_mul_createOp_of_ne (by decide)
  calc
    createOp 2 * annihilOp 2 * (createOp 3 * annihilOp 3)
        = createOp 2 * (annihilOp 2 * createOp 3) * annihilOp 3 := by noncomm_ring
    _ = createOp 2 * (createOp 3 * annihilOp 2) * annihilOp 3 := by rw [h23]
    _ = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 := by noncomm_ring

private lemma numberOp_three_mul_two :
    numberOp 3 * numberOp 2 = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 := by
  rw [numberOp_def, numberOp_def]
  have h32 : annihilOp 3 * createOp 2 = createOp 2 * annihilOp 3 :=
    annihilOp_mul_createOp_of_ne (by decide)
  have hc : createOp 3 * createOp 2 = createOp 2 * createOp 3 := createOp_mul_comm 3 2
  have ha : annihilOp 3 * annihilOp 2 = annihilOp 2 * annihilOp 3 := annihilOp_mul_comm 3 2
  calc
    createOp 3 * annihilOp 3 * (createOp 2 * annihilOp 2)
        = createOp 3 * (annihilOp 3 * createOp 2) * annihilOp 2 := by noncomm_ring
    _ = createOp 3 * (createOp 2 * annihilOp 3) * annihilOp 2 := by rw [h32]
    _ = (createOp 3 * createOp 2) * (annihilOp 3 * annihilOp 2) := by noncomm_ring
    _ = (createOp 2 * createOp 3) * (annihilOp 2 * annihilOp 3) := by rw [hc, ha]
    _ = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 := by noncomm_ring

/-- Corrected normal-ordered expansion of $\mathcal{H}^2$:
$\mathcal{H}^2 = (\hat{a}_2^\dagger)^2 \hat{a}_3^2 + (\hat{a}_3^\dagger)^2 \hat{a}_2^2
+ 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}$. -/
theorem hoppingH_sq_normal_order :
    hoppingH ^ 2 =
      createOp 2 ^ 2 * annihilOp 3 ^ 2 + createOp 3 ^ 2 * annihilOp 2 ^ 2 +
        (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) + dimerNumberOp := by
  have h32 : annihilOp 3 * createOp 2 = createOp 2 * annihilOp 3 :=
    annihilOp_mul_createOp_of_ne (by decide)
  have h23 : annihilOp 2 * createOp 3 = createOp 3 * annihilOp 2 :=
    annihilOp_mul_createOp_of_ne (by decide)
  have hc : createOp 3 * createOp 2 = createOp 2 * createOp 3 := createOp_mul_comm 3 2
  have ha : annihilOp 3 * annihilOp 2 = annihilOp 2 * annihilOp 3 := annihilOp_mul_comm 3 2
  have ht1 : createOp 2 * annihilOp 3 * (createOp 2 * annihilOp 3) =
      createOp 2 ^ 2 * annihilOp 3 ^ 2 := by
    rw [sq, sq]
    calc
      createOp 2 * annihilOp 3 * (createOp 2 * annihilOp 3)
          = createOp 2 * (annihilOp 3 * createOp 2) * annihilOp 3 := by noncomm_ring
      _ = createOp 2 * (createOp 2 * annihilOp 3) * annihilOp 3 := by rw [h32]
      _ = createOp 2 * createOp 2 * (annihilOp 3 * annihilOp 3) := by noncomm_ring
  have ht2 : createOp 3 * annihilOp 2 * (createOp 3 * annihilOp 2) =
      createOp 3 ^ 2 * annihilOp 2 ^ 2 := by
    rw [sq, sq]
    calc
      createOp 3 * annihilOp 2 * (createOp 3 * annihilOp 2)
          = createOp 3 * (annihilOp 2 * createOp 3) * annihilOp 2 := by noncomm_ring
      _ = createOp 3 * (createOp 3 * annihilOp 2) * annihilOp 2 := by rw [h23]
      _ = createOp 3 * createOp 3 * (annihilOp 2 * annihilOp 2) := by noncomm_ring
  have ht3 : createOp 2 * annihilOp 3 * (createOp 3 * annihilOp 2) =
      createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 + numberOp 2 := by
    rw [numberOp_def]
    calc
      createOp 2 * annihilOp 3 * (createOp 3 * annihilOp 2)
          = createOp 2 * (annihilOp 3 * createOp 3) * annihilOp 2 := by noncomm_ring
      _ = createOp 2 * (createOp 3 * annihilOp 3 + 1) * annihilOp 2 := by
          rw [annihilOp_mul_createOp_self 3]
      _ = createOp 2 * createOp 3 * (annihilOp 3 * annihilOp 2) + createOp 2 * annihilOp 2 := by
          noncomm_ring
      _ = createOp 2 * createOp 3 * (annihilOp 2 * annihilOp 3) + createOp 2 * annihilOp 2 := by
          rw [ha]
      _ = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 + createOp 2 * annihilOp 2 := by
          noncomm_ring
  have ht4 : createOp 3 * annihilOp 2 * (createOp 2 * annihilOp 3) =
      createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 + numberOp 3 := by
    rw [numberOp_def]
    calc
      createOp 3 * annihilOp 2 * (createOp 2 * annihilOp 3)
          = createOp 3 * (annihilOp 2 * createOp 2) * annihilOp 3 := by noncomm_ring
      _ = createOp 3 * (createOp 2 * annihilOp 2 + 1) * annihilOp 3 := by
          rw [annihilOp_mul_createOp_self 2]
      _ = (createOp 3 * createOp 2) * annihilOp 2 * annihilOp 3 + createOp 3 * annihilOp 3 := by
          noncomm_ring
      _ = createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 + createOp 3 * annihilOp 3 := by
          rw [hc]
  rw [sq, hoppingH_def, dimerNumberOp_def, add_mul, mul_add, mul_add, ht1, ht2, ht3, ht4,
    show (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) =
      createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 +
        createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
  abel

/-- Counterexample refuting the printed sign error in the normal-ordered expansion of
$\mathcal{H}^2$: evaluating both sides on $|2^1 3^1\rangle$ gives $4|2^1 3^1\rangle \ne 0$. -/
theorem erratum_hoppingH_sq_counterexample :
    hoppingH ^ 2 ≠
      createOp 2 ^ 2 * annihilOp 3 ^ 2 + createOp 3 ^ 2 * annihilOp 2 ^ 2 -
        (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) + dimerNumberOp := by
  intro h
  rw [hoppingH_sq_normal_order] at h
  have hdiff : createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 = 0 := by
    have h1 := sub_eq_zero.mpr h
    have h2 : (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) +
        (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) = 0 := by
      abel_nf at h1 ⊢
      exact h1
    rw [← add_smul] at h2
    norm_num at h2
    exact h2
  have heval := congr_arg (fun T : Module.End ℂ FockCore => T (dimerKet 1 1)) hdiff
  simp only [LinearMap.zero_apply, mul_apply_end, annihilOp_three_dimerKet,
    annihilOp_two_dimerKet, createOp_three_dimerKet, createOp_two_dimerKet, Nat.cast_one,
    Real.sqrt_one, ofReal_one, one_smul, Nat.sub_self, Nat.cast_zero, zero_add] at heval
  have hne : dimerKet 1 1 ≠ 0 := by
    rw [dimerKet_def]; exact ket_ne_zero (dimerIndex 1 1)
  exact hne heval

/-- Corrected normal-ordered expansion of $\hat{N}^2$:
$\hat{N}^2 = (\hat{a}_2^\dagger)^2 \hat{a}_2^2 + (\hat{a}_3^\dagger)^2 \hat{a}_3^2
+ 2 \hat{a}_2^\dagger \hat{a}_3^\dagger \hat{a}_2 \hat{a}_3 + \hat{N}$. -/
theorem dimerNumberOp_sq_normal_order :
    dimerNumberOp ^ 2 =
      createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2 +
        (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) + dimerNumberOp := by
  rw [sq, dimerNumberOp_def, add_mul, mul_add, mul_add, ← sq, ← sq, numberOp_sq 2, numberOp_sq 3,
    numberOp_two_mul_three, numberOp_three_mul_two,
    show (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) =
      createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 +
        createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3 by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
  abel

/-- Counterexample refuting the printed sign error in the normal-ordered expansion of
$\hat{N}^2$: evaluating both sides on $|2^2 3^0\rangle$ gives $4|2^2 3^0\rangle \ne 0$. -/
theorem erratum_dimerNumberOp_sq_counterexample :
    dimerNumberOp ^ 2 ≠
      -(createOp 2 ^ 2 * annihilOp 2 ^ 2) - createOp 3 ^ 2 * annihilOp 3 ^ 2 +
        (2 : ℂ) • (createOp 2 * createOp 3 * annihilOp 2 * annihilOp 3) + dimerNumberOp := by
  intro h
  rw [dimerNumberOp_sq_normal_order] at h
  have hdiff : (2 : ℂ) • (createOp 2 ^ 2 * annihilOp 2 ^ 2 +
      createOp 3 ^ 2 * annihilOp 3 ^ 2) = 0 := by
    have h1 := sub_eq_zero.mpr h
    have h2 : (createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2) +
        (createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2) = 0 := by
      abel_nf at h1 ⊢
      exact h1
    rwa [show (2 : ℂ) • (createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2) =
      (createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2) +
        (createOp 2 ^ 2 * annihilOp 2 ^ 2 + createOp 3 ^ 2 * annihilOp 3 ^ 2) by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
  have heval := congr_arg (fun T : Module.End ℂ FockCore => T (dimerKet 2 0)) hdiff
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.zero_apply, sq, mul_apply_end,
    annihilOp_three_dimerKet, annihilOp_two_dimerKet, createOp_two_dimerKet, map_smul, map_zero,
    add_zero, Nat.cast_zero, Real.sqrt_zero, ofReal_zero, zero_smul, Nat.cast_ofNat,
    Nat.reduceSub, Nat.cast_one, Real.sqrt_one, ofReal_one, one_smul, zero_add, smul_smul] at heval
  have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [show (1 : ℝ) + 1 = 2 by norm_num, hsqrt2] at heval
  have h4 : (4 : ℂ) • dimerKet 2 0 = 0 := by
    simpa [show (2 : ℂ) * 2 = 4 by norm_num] using heval
  have hne : dimerKet 2 0 ≠ 0 := by
    rw [dimerKet_def]; exact ket_ne_zero (dimerIndex 2 0)
  exact hne ((smul_eq_zero.mp h4).resolve_left (by norm_num))

/-! ## Sector-Level Unitary Evolution $e^{i\mathcal{H}^2 t}$ and Evolved Coherent States -/

/-- The homogeneous $k$-particle sector of the evolved coherent state
$|w, z, t\rangle = e^{i\mathcal{H}^2 t}|w, z\rangle$. -/
noncomputable def evolvedSector (w z : ℂ) (t : ℝ) (k : ℕ) : FockCore :=
  ∑ m ∈ Finset.range (k + 1),
    (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ) *
      Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)))) • eigenvec k m

lemma evolvedSector_def (w z : ℂ) (t : ℝ) (k : ℕ) :
    evolvedSector w z t k =
      ∑ m ∈ Finset.range (k + 1),
        (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ) *
          Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)))) •
          eigenvec k m := by rfl

/-- Every evolved coherent sector `evolvedSector w z t k` lies in $\mathbb{H}^{\odot k}$. -/
theorem evolvedSector_mem_dimerSubspace (w z : ℂ) (t : ℝ) (k : ℕ) :
    evolvedSector w z t k ∈ dimerSubspace k := by
  rw [evolvedSector_def]
  exact Submodule.sum_mem _ fun m hm =>
    Submodule.smul_mem _ _ (eigenvec_mem_dimerSubspace k m
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))

/-- The sector-level unitary evolution operator $e^{i\mathcal{H}^2 t} P_k$ acting via spectral
decomposition in the orthonormal eigenbasis of $\mathcal{H}\big|_{\mathbb{H}^{\odot k}}$. -/
noncomputable def hoppingSqExpSector (t : ℝ) (k : ℕ) : Module.End ℂ FockCore :=
  { toFun := fun v =>
      ∑ m ∈ Finset.range (k + 1),
        (Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) *
          ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ) • normalizedEigenvec k m
    map_add' := fun u v => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_add, inner_add_right, mul_add, add_smul]
    map_smul' := fun c v => by
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, inner_smul_right, smul_smul]; congr 1; ring }

lemma hoppingSqExpSector_apply (t : ℝ) (k : ℕ) (v : FockCore) :
    hoppingSqExpSector t k v =
      ∑ m ∈ Finset.range (k + 1),
        (Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) *
          ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ) • normalizedEigenvec k m := by rfl

/-- Every vector in the image of `hoppingSqExpSector t k` lies in $\mathbb{H}^{\odot k}$. -/
theorem hoppingSqExpSector_mem_dimerSubspace (t : ℝ) (k : ℕ) (v : FockCore) :
    hoppingSqExpSector t k v ∈ dimerSubspace k := by
  rw [hoppingSqExpSector_apply]
  exact Submodule.sum_mem _ fun m hm =>
    Submodule.smul_mem _ _ (normalizedEigenvec_mem_dimerSubspace k m
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))

/-- Action of `hoppingSqExpSector t k` on a normalized eigenvector `normalizedEigenvec k m`. -/
theorem hoppingSqExpSector_normalizedEigenvec (t : ℝ) (k m : ℕ) (hm : m ≤ k) :
    hoppingSqExpSector t k (normalizedEigenvec k m) =
      Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) •
        normalizedEigenvec k m := by
  rw [hoppingSqExpSector_apply, Finset.sum_eq_single m]
  · rw [inner_normalizedEigenvec k m k m hm hm, ite_eq_left ⟨rfl, rfl⟩, mul_one]
  · intro m' hm' hm'm
    rw [inner_normalizedEigenvec k m' k m (Nat.le_of_lt_succ (Finset.mem_range.mp hm')) hm,
      ite_eq_right (fun h => hm'm h.2), mul_zero, zero_smul]
  · intro hnm; exact False.elim (hnm (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- Action of `hoppingSqExpSector t k` on an unnormalized eigenvector `eigenvec k m`. -/
theorem hoppingSqExpSector_eigenvec (t : ℝ) (k m : ℕ) (hm : m ≤ k) :
    hoppingSqExpSector t k (eigenvec k m) =
      Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) • eigenvec k m := by
  have hpos : (0 : ℝ) < (m.factorial : ℝ) * ((k - m).factorial : ℝ) := by positivity
  have hne : ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have heq : eigenvec k m =
      ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) • normalizedEigenvec k m := by
    rw [normalizedEigenvec_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [heq, map_smul, hoppingSqExpSector_normalizedEigenvec t k m hm, smul_comm]

/-- At $t = 0$, `hoppingSqExpSector 0 k` acts as the identity on $\mathbb{H}^{\odot k}$. -/
theorem hoppingSqExpSector_zero (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    hoppingSqExpSector 0 k v = v := by
  rw [hoppingSqExpSector_apply]
  have hexp := mem_dimerSubspace_eq_sum_normalizedEigenvec k hv
  rw [Fin.sum_univ_eq_sum_range (fun m =>
    ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ • normalizedEigenvec k m)] at hexp
  conv_rhs => rw [hexp]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

/-- Group composition law $e^{i\mathcal{H}^2 (s+t)} P_k = e^{i\mathcal{H}^2 s} e^{i\mathcal{H}^2 t}
P_k$ on `FockCore` (and in particular on $\mathbb{H}^{\odot k}$). -/
theorem hoppingSqExpSector_add (s t : ℝ) (k : ℕ) (v : FockCore) :
    hoppingSqExpSector (s + t) k v = hoppingSqExpSector s k (hoppingSqExpSector t k v) := by
  conv_rhs =>
    rw [hoppingSqExpSector_apply t k v, map_sum]
  rw [hoppingSqExpSector_apply (s + t) k v]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_smul, hoppingSqExpSector_normalizedEigenvec s k m hmk, smul_smul]
  congr 1
  rw [mul_right_comm, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma norm_cexp_I_mul_real_sq (k m : ℕ) (t : ℝ) :
    ‖Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)))‖ = 1 := by
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)) =
      (((-(k : ℝ) + 2 * (m : ℝ)) ^ 2 * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sq_sum_normalizedEigenvec (k : ℕ) (a : ℕ → ℂ) :
    ‖toHilbert (∑ m ∈ Finset.range (k + 1), a m • normalizedEigenvec k m)‖ ^ 2 =
      ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 := by
  apply ofReal_injective
  have hself : ((‖toHilbert (∑ m ∈ Finset.range (k + 1),
        a m • normalizedEigenvec k m)‖ ^ 2 : ℝ) : ℂ) =
      ⟪toHilbert (∑ m ∈ Finset.range (k + 1), a m • normalizedEigenvec k m),
        toHilbert (∑ m ∈ Finset.range (k + 1), a m • normalizedEigenvec k m)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hself, map_sum, sum_inner, ofReal_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [map_smul, inner_smul_left, inner_smul_right,
      inner_normalizedEigenvec k m k m hmk hmk, ite_eq_left ⟨rfl, rfl⟩, mul_one, Complex.conj_mul']
    push_cast; rfl
  · intro m' hm' hm'm
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_normalizedEigenvec k m k m' hmk (Nat.le_of_lt_succ (Finset.mem_range.mp hm')),
      ite_eq_right (fun h => hm'm h.2.symm), mul_zero, mul_zero]
  · intro hnm; exact False.elim (hnm hm)

/-- Unitarity (norm preservation) of `hoppingSqExpSector t k` on $\mathbb{H}^{\odot k}$. -/
theorem norm_hoppingSqExpSector (t : ℝ) (k : ℕ) {v : FockCore} (hv : v ∈ dimerSubspace k) :
    ‖toHilbert (hoppingSqExpSector t k v)‖ = ‖toHilbert v‖ := by
  have hsq : ‖toHilbert (hoppingSqExpSector t k v)‖ ^ 2 = ‖toHilbert v‖ ^ 2 := by
    conv_rhs => rw [← hoppingSqExpSector_zero k hv]
    rw [hoppingSqExpSector_apply t k v, hoppingSqExpSector_apply 0 k v,
      norm_sq_sum_normalizedEigenvec, norm_sq_sum_normalizedEigenvec]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_mul, norm_mul, norm_cexp_I_mul_real_sq k m t, norm_cexp_I_mul_real_sq k m 0]
  nlinarith [norm_nonneg (toHilbert (hoppingSqExpSector t k v)), norm_nonneg (toHilbert v)]

/-- `hoppingSqExpSector t k` maps the $k$-particle coherent sector `coherentSector w z k` to
`evolvedSector w z t k`. -/
theorem hoppingSqExpSector_coherentSector (w z : ℂ) (t : ℝ) (k : ℕ) :
    hoppingSqExpSector t k (coherentSector w z k) = evolvedSector w z t k := by
  rw [coherentSector_def, evolvedSector_def, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_smul, hoppingSqExpSector_eigenvec t k m hmk, smul_smul, mul_comm]

private lemma hoppingH_sq_normalizedEigenvec (k m : ℕ) (hm : m ≤ k) :
    (hoppingH ^ 2) (normalizedEigenvec k m) =
      ((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) • normalizedEigenvec k m := by
  rw [sq, mul_apply_end, hoppingH_normalizedEigenvec k m hm, map_smul,
    hoppingH_normalizedEigenvec k m hm, smul_smul, sq]

/-- Exact Schrödinger equation $\frac{d}{dt}\psi_k(t) = i\mathcal{H}^2 \psi_k(t)$ on `FockHilbert`
for the sector-level evolution $\psi_k(t) = e^{i\mathcal{H}^2 t} P_k v$. -/
theorem hasDerivAt_toHilbert_hoppingSqExpSector (k : ℕ) (v : FockCore) (t : ℝ) :
    HasDerivAt (fun s : ℝ => toHilbert (hoppingSqExpSector s k v))
      (Complex.I • toHilbert ((hoppingH ^ 2) (hoppingSqExpSector t k v))) t := by
  have hfun : (fun s : ℝ => toHilbert (hoppingSqExpSector s k v)) =
      fun s : ℝ => ∑ m ∈ Finset.range (k + 1),
        (Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (s : ℂ))) *
          ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ) •
          toHilbert (normalizedEigenvec k m) := by
    ext s
    rw [hoppingSqExpSector_apply, map_sum]
    exact congr_fun (congr_arg _ (Finset.sum_congr rfl fun m _ => map_smul _ _ _)) _
  have hderiv :
      HasDerivAt (fun s : ℝ => ∑ m ∈ Finset.range (k + 1),
          (Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (s : ℂ))) *
            ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ) •
            toHilbert (normalizedEigenvec k m))
        (∑ m ∈ Finset.range (k + 1),
          (Complex.I * ((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) *
            Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) *
            ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ) •
            toHilbert (normalizedEigenvec k m)) t := by
    refine HasDerivAt.fun_sum fun m _ => ?_
    set a : ℂ := Complex.I * ((-(k : ℂ) + 2 * (m : ℂ)) ^ 2)
    set c : ℂ := ⟪toHilbert (normalizedEigenvec k m), toHilbert v⟫_ℂ
    set e : FockHilbert := toHilbert (normalizedEigenvec k m)
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hlin : HasDerivAt (fun s : ℝ => a * (s : ℂ)) (a * 1) t :=
      hofReal.const_mul a
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ)) * c)
        (Complex.exp (a * (t : ℂ)) * (a * 1) * c) t :=
      (hlin.cexp).mul_const c
    let L : ℂ →L[ℝ] FockHilbert :=
      (ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ
    have hvec : HasDerivAt (fun s : ℝ => L (Complex.exp (a * (s : ℂ)) * c))
        (L (Complex.exp (a * (t : ℂ)) * (a * 1) * c)) t :=
      L.hasFDerivAt.comp_hasDerivAt t hexp
    have hL : ∀ z : ℂ, L z = z • e := fun _ => rfl
    simp_rw [hL] at hvec
    have harg : ∀ s : ℝ, Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (s : ℂ)) = a * (s : ℂ) :=
      fun s => by dsimp only [a]; ring
    simp_rw [harg]
    have hder : Complex.I * ((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * Complex.exp (a * (t : ℂ)) * c =
        Complex.exp (a * (t : ℂ)) * (a * 1) * c := by
      dsimp only [a]; ring
    rw [hder]
    exact hvec
  rw [hfun]
  convert hderiv using 1
  rw [hoppingSqExpSector_apply, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_smul, hoppingH_sq_normalizedEigenvec k m hmk, map_smul, map_smul, smul_smul, smul_smul]
  congr 1; ring

private lemma summable_sqrt_pow_div_factorial {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun k : ℕ => Real.sqrt (R ^ k / (k.factorial : ℝ))) := by
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hexp : Summable (fun k : ℕ => (2 * R) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (2 * R)
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_) (hgeom.add hexp)
  have h1 : Real.sqrt (R ^ k / (k.factorial : ℝ)) =
      ((2 : ℝ)⁻¹) ^ k * Real.sqrt ((4 * R) ^ k / (k.factorial : ℝ)) := by
    rw [← Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k),
      ← Real.sqrt_mul (by positivity)]
    congr 1; rw [← mul_div_assoc]; congr 1
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; congr 1; ring
  have hsq : Real.sqrt ((4 * R) ^ k / (k.factorial : ℝ)) ≤
      1 + (4 * R) ^ k / (k.factorial : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [div_nonneg (pow_nonneg (by positivity : 0 ≤ 4 * R) k)
      (Nat.cast_nonneg (α := ℝ) k.factorial)]
  rw [h1]
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  rw [mul_add, mul_one, ← mul_div_assoc, ← mul_pow]; congr 2; ring

/-- The series of evolved $k$-particle coherent sectors is absolutely summable in `FockHilbert`. -/
theorem summable_evolvedSector (w z : ℂ) (t : ℝ) :
    Summable (fun k : ℕ => toHilbert (evolvedSector w z t k)) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ k : ℕ, ‖toHilbert (evolvedSector w z t k)‖ =
      Real.sqrt ((‖w‖ ^ 2 + ‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := fun k => by
    rw [← hoppingSqExpSector_coherentSector,
      norm_hoppingSqExpSector t k (coherentSector_mem_dimerSubspace w z k),
      ← norm_sq_coherentSector w z k, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm]
  exact summable_sqrt_pow_div_factorial (by positivity)

/-- The time-evolved two-mode coherent state $|w, z, t\rangle = e^{i\mathcal{H}^2 t}|w, z\rangle$
in `FockHilbert`. -/
noncomputable def evolvedCoherentState (w z : ℂ) (t : ℝ) : FockHilbert :=
  coherentPrefactor w z • ∑' k : ℕ, toHilbert (evolvedSector w z t k)

lemma evolvedCoherentState_def (w z : ℂ) (t : ℝ) :
    evolvedCoherentState w z t =
      coherentPrefactor w z • ∑' k : ℕ, toHilbert (evolvedSector w z t k) := by rfl

/-- Series expansion of `evolvedCoherentState w z t` over homogeneous $k$-particle sectors. -/
theorem hasSum_evolvedCoherentState (w z : ℂ) (t : ℝ) :
    HasSum (fun k : ℕ => coherentPrefactor w z • toHilbert (evolvedSector w z t k))
      (evolvedCoherentState w z t) := by
  rw [evolvedCoherentState_def]
  exact (summable_evolvedSector w z t).hasSum.const_smul (coherentPrefactor w z)

/-- Initial condition: at $t = 0$, `evolvedCoherentState w z 0` coincides with
`coherentState w z`. -/
theorem evolvedCoherentState_zero (w z : ℂ) :
    evolvedCoherentState w z 0 = coherentState w z := by
  rw [evolvedCoherentState_def, coherentState_def]
  congr 1
  refine tsum_congr fun k => congr_arg toHilbert ?_
  rw [← hoppingSqExpSector_coherentSector,
    hoppingSqExpSector_zero k (coherentSector_mem_dimerSubspace w z k)]

private lemma inner_tsum_left_cat {f : ℕ → FockHilbert} (hf : Summable f) (y : FockHilbert) :
    ⟪∑' k, f k, y⟫_ℂ = ∑' k, ⟪f k, y⟫_ℂ := by
  have h1 := (hf.hasSum.map (innerSL ℂ y) (innerSL ℂ y).continuous).tsum_eq
  change ∑' k, ⟪y, f k⟫_ℂ = ⟪y, ∑' k, f k⟫_ℂ at h1
  rw [← inner_conj_symm (∑' k, f k) y, ← h1, Complex.conj_tsum]
  exact tsum_congr fun k => inner_conj_symm (f k) y

private lemma inner_tsum_right_cat (x : FockHilbert) {g : ℕ → FockHilbert} (hg : Summable g) :
    ⟪x, ∑' k, g k⟫_ℂ = ∑' k, ⟪x, g k⟫_ℂ :=
  ((hg.hasSum.map (innerSL ℂ x) (innerSL ℂ x).continuous).tsum_eq).symm

/-- Every evolved coherent state `evolvedCoherentState w z t` has unit norm in `FockHilbert`. -/
theorem norm_evolvedCoherentState (w z : ℂ) (t : ℝ) : ‖evolvedCoherentState w z t‖ = 1 := by
  have hinner : ⟪evolvedCoherentState w z t, evolvedCoherentState w z t⟫_ℂ =
      ⟪coherentState w z, coherentState w z⟫_ℂ := by
    rw [evolvedCoherentState_def, coherentState_def, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right,
      inner_tsum_left_cat (summable_evolvedSector w z t),
      inner_tsum_left_cat (summable_coherentSector w z)]
    congr 2
    refine tsum_congr fun k => ?_
    rw [inner_tsum_right_cat _ (summable_evolvedSector w z t),
      inner_tsum_right_cat _ (summable_coherentSector w z),
      tsum_eq_single k, tsum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← hoppingSqExpSector_coherentSector,
        norm_hoppingSqExpSector t k (coherentSector_mem_dimerSubspace w z k)]
    · intro k' hk'
      exact inner_eq_zero_of_mem_dimerSubspace hk'.symm (coherentSector_mem_dimerSubspace w z k)
        (coherentSector_mem_dimerSubspace w z k')
    · intro k' hk'
      exact inner_eq_zero_of_mem_dimerSubspace hk'.symm
        (evolvedSector_mem_dimerSubspace w z t k) (evolvedSector_mem_dimerSubspace w z t k')
  have hsq : ‖evolvedCoherentState w z t‖ ^ 2 = 1 := by
    apply ofReal_injective
    have h1 : ((‖evolvedCoherentState w z t‖ ^ 2 : ℝ) : ℂ) =
        ⟪evolvedCoherentState w z t, evolvedCoherentState w z t⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ((‖coherentState w z‖ ^ 2 : ℝ) : ℂ) = ⟪coherentState w z, coherentState w z⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h1, hinner, ← h2, norm_coherentState]; norm_num
  nlinarith [norm_nonneg (evolvedCoherentState w z t)]

/-- Eigenbasis overlap of `evolvedCoherentState w z t`: evolution multiplies each eigencomponent
by the phase $e^{i(-k+2m)^2 t}$. -/
theorem inner_normalizedEigenvec_evolvedCoherentState (w z : ℂ) (t : ℝ) (k m : ℕ) (hm : m ≤ k) :
    ⟪toHilbert (normalizedEigenvec k m), evolvedCoherentState w z t⟫_ℂ =
      Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ))) *
        ⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ := by
  have hevol : ⟪toHilbert (normalizedEigenvec k m), evolvedCoherentState w z t⟫_ℂ =
      coherentPrefactor w z *
        ⟪toHilbert (normalizedEigenvec k m), toHilbert (evolvedSector w z t k)⟫_ℂ := by
    have h := (hasSum_evolvedCoherentState w z t).map
      (innerSL ℂ (toHilbert (normalizedEigenvec k m)))
      (innerSL ℂ (toHilbert (normalizedEigenvec k m))).continuous
    change HasSum (fun k' => ⟪toHilbert (normalizedEigenvec k m),
        coherentPrefactor w z • toHilbert (evolvedSector w z t k')⟫_ℂ)
      ⟪toHilbert (normalizedEigenvec k m), evolvedCoherentState w z t⟫_ℂ at h
    rw [← h.tsum_eq, tsum_eq_single k, inner_smul_right]
    intro k' hk'
    rw [inner_smul_right,
      inner_eq_zero_of_mem_dimerSubspace hk'.symm (normalizedEigenvec_mem_dimerSubspace k m hm)
        (evolvedSector_mem_dimerSubspace w z t k'),
      mul_zero]
  have hinit : ⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ =
      coherentPrefactor w z *
        ⟪toHilbert (normalizedEigenvec k m), toHilbert (coherentSector w z k)⟫_ℂ := by
    have h := (hasSum_coherentState w z).map
      (innerSL ℂ (toHilbert (normalizedEigenvec k m)))
      (innerSL ℂ (toHilbert (normalizedEigenvec k m))).continuous
    change HasSum (fun k' => ⟪toHilbert (normalizedEigenvec k m),
        coherentPrefactor w z • toHilbert (coherentSector w z k')⟫_ℂ)
      ⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ at h
    rw [← h.tsum_eq, tsum_eq_single k, inner_smul_right]
    intro k' hk'
    rw [inner_smul_right,
      inner_eq_zero_of_mem_dimerSubspace hk'.symm (normalizedEigenvec_mem_dimerSubspace k m hm)
        (coherentSector_mem_dimerSubspace w z k'),
      mul_zero]
  rw [hevol, hinit, ← hoppingSqExpSector_coherentSector, hoppingSqExpSector_apply, map_sum,
    inner_sum, Finset.sum_eq_single m]
  · rw [map_smul, inner_smul_right, inner_normalizedEigenvec k m k m hm hm, ite_eq_left ⟨rfl, rfl⟩,
      mul_one]; ring
  · intro m' hm' hm'm
    rw [map_smul, inner_smul_right,
      inner_normalizedEigenvec k m k m' hm (Nat.le_of_lt_succ (Finset.mem_range.mp hm')),
      ite_eq_right (fun h => hm'm h.2.symm), mul_zero]
  · intro hnm; exact False.elim (hnm (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-! ## Periodicity and $\pi$-Phase Reflection -/

private lemma coherentPrefactor_neg (w z : ℂ) :
    coherentPrefactor (-w) (-z) = coherentPrefactor w z := by
  rw [coherentPrefactor_def, coherentPrefactor_def, norm_neg, norm_neg]

private lemma neg_pow_mul_neg_pow (w z : ℂ) {k m : ℕ} (hm : m ≤ k) :
    (-w) ^ m * (-z) ^ (k - m) = (-1 : ℂ) ^ k * (w ^ m * z ^ (k - m)) := by
  rw [neg_eq_neg_one_mul w, neg_eq_neg_one_mul z, mul_pow, mul_pow]
  calc
    (-1 : ℂ) ^ m * w ^ m * ((-1 : ℂ) ^ (k - m) * z ^ (k - m))
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (k - m)) * (w ^ m * z ^ (k - m)) := by ring
    _ = (-1 : ℂ) ^ (m + (k - m)) * (w ^ m * z ^ (k - m)) := by rw [pow_add]
    _ = (-1 : ℂ) ^ k * (w ^ m * z ^ (k - m)) := by rw [Nat.add_sub_of_le hm]

/-- Half-period phase identity $e^{i(-k+2m)^2 \pi} = (-1)^k$ for all $k, m \in \mathbb{N}$. -/
theorem cexp_eigenval_sq_mul_pi (k m : ℕ) :
    Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (Real.pi : ℂ))) = (-1 : ℂ) ^ k := by
  have heven : Even ((k : ℤ) * ((k : ℤ) - 1)) := by
    rcases Int.even_or_odd (k : ℤ) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * ((k : ℤ) - 1), by rw [hr]; ring⟩
    · exact ⟨(k : ℤ) * r, by rw [hr]; ring⟩
  rcases heven with ⟨q, hq⟩
  set N : ℤ := q - 2 * (k : ℤ) * (m : ℤ) + 2 * (m : ℤ) ^ 2
  have hsq : (-(k : ℤ) + 2 * (m : ℤ)) ^ 2 = (k : ℤ) + 2 * N := by
    have hq' : (k : ℤ) * ((k : ℤ) - 1) = 2 * q := by linarith
    dsimp [N]; nlinarith
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (Real.pi : ℂ)) =
      (k : ℂ) * ((Real.pi : ℂ) * Complex.I) + (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hsqC : (-(k : ℂ) + 2 * (m : ℂ)) ^ 2 = (k : ℂ) + 2 * (N : ℂ) := by
      exact_mod_cast hsq
    rw [hsqC]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

/-- $2\pi$-periodicity of the evolved coherent state: $|w, z, t + 2\pi\rangle = |w, z, t\rangle$. -/
theorem evolvedCoherentState_add_two_pi (w z : ℂ) (t : ℝ) :
    evolvedCoherentState w z (t + 2 * Real.pi) = evolvedCoherentState w z t := by
  rw [evolvedCoherentState_def, evolvedCoherentState_def]
  congr 1
  refine tsum_congr fun k => congr_arg toHilbert ?_
  rw [evolvedSector_def, evolvedSector_def]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 2
  set n : ℤ := (-(k : ℤ) + 2 * (m : ℤ)) ^ 2
  have hn : (-(k : ℂ) + 2 * (m : ℂ)) ^ 2 = (n : ℂ) := by dsimp [n]; push_cast; ring
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hn]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Half-period sign reflection: $|w, z, t + \pi\rangle = |-w, -z, t\rangle$. -/
theorem evolvedCoherentState_add_pi (w z : ℂ) (t : ℝ) :
    evolvedCoherentState w z (t + Real.pi) = evolvedCoherentState (-w) (-z) t := by
  rw [evolvedCoherentState_def, evolvedCoherentState_def, coherentPrefactor_neg]
  congr 1
  refine tsum_congr fun k => congr_arg toHilbert ?_
  rw [evolvedSector_def, evolvedSector_def]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  congr 1
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((t + Real.pi : ℝ) : ℂ)) =
      Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)) +
        Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (Real.pi : ℂ)) := by
    push_cast; ring
  rw [harg, Complex.exp_add, cexp_eigenval_sq_mul_pi, neg_pow_mul_neg_pow w z hmk]
  ring

/-! ## Quarter-Period Gauss Phase Identity and Schrödinger Cat State Formation -/

/-- Quarter-period phase reduction: $e^{i(-k+2m)^2 \pi/2} = e^{i k^2 \pi/2}$ is independent of
$m$. -/
theorem cexp_eigenval_sq_mul_pi_div_two (k m : ℕ) :
    Complex.exp (Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((Real.pi / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((k : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ))) := by
  set q : ℤ := (m : ℤ) ^ 2 - (k : ℤ) * (m : ℤ)
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * ((k : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ)) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [q]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Quarter-period Gauss phase identity:
$e^{i k^2 \pi/2} = \frac{1}{\sqrt{2}}\bigl(e^{i\pi/4} + (-1)^k e^{-i\pi/4}\bigr)$. -/
theorem cexp_sq_mul_pi_div_two_eq (k : ℕ) :
    Complex.exp (Complex.I * ((k : ℂ) ^ 2 * ((Real.pi / 2 : ℝ) : ℂ))) =
      ((Real.sqrt 2 : ℂ)⁻¹) *
        (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) +
          (-1 : ℂ) ^ k * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hneg : Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
    rw [show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  rw [hpos, hneg]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have harg : Complex.I * ((((j + j : ℕ) : ℂ) ^ 2) * ((Real.pi / 2 : ℝ) : ℂ)) =
        (((j : ℤ) ^ 2 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    have hsign : (-1 : ℂ) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [harg, Complex.exp_int_mul_two_pi_mul_I, hsign]
    field_simp [hsqrt2_ne]
    ring
  · have harg : Complex.I * ((((2 * j + 1 : ℕ) : ℂ) ^ 2) * ((Real.pi / 2 : ℝ) : ℂ)) =
        ((Real.pi : ℂ) / 2) * Complex.I +
          ((((j : ℤ) ^ 2 + (j : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    have hsign : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_div_two_mul_I, hsign]
    field_simp [hsqrt2_ne]
    ring

private lemma evolvedSector_add_pi_div_two (w z : ℂ) (t : ℝ) (k : ℕ) :
    evolvedSector w z (t + Real.pi / 2) k =
      (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        evolvedSector w z t k +
      (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        evolvedSector (-w) (-z) t k := by
  rw [evolvedSector_def, evolvedSector_def, evolvedSector_def, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  have harg : Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((t + Real.pi / 2 : ℝ) : ℂ)) =
      Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * (t : ℂ)) +
        Complex.I * (((-(k : ℂ) + 2 * (m : ℂ)) ^ 2) * ((Real.pi / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [harg, Complex.exp_add, cexp_eigenval_sq_mul_pi_div_two, cexp_sq_mul_pi_div_two_eq,
    neg_pow_mul_neg_pow w z hmk, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Quarter-period Schrödinger cat state formation:
$|w, z, t + \pi/2\rangle = \frac{e^{i\pi/4}}{\sqrt{2}}|w, z, t\rangle
+ \frac{e^{-i\pi/4}}{\sqrt{2}}|-w, -z, t\rangle$. -/
theorem evolvedCoherentState_add_pi_div_two (w z : ℂ) (t : ℝ) :
    evolvedCoherentState w z (t + Real.pi / 2) =
      (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        evolvedCoherentState w z t +
      (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        evolvedCoherentState (-w) (-z) t := by
  set c₁ : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)
  set c₂ : ℂ := Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)
  have hlhs := hasSum_evolvedCoherentState w z (t + Real.pi / 2)
  have hrhs := ((hasSum_evolvedCoherentState w z t).const_smul c₁).add
    ((hasSum_evolvedCoherentState (-w) (-z) t).const_smul c₂)
  refine hlhs.unique (hrhs.congr_fun fun k => ?_)
  rw [evolvedSector_add_pi_div_two w z t k, map_add, map_smul, map_smul, smul_add, smul_comm,
    smul_comm (coherentPrefactor w z) c₂, coherentPrefactor_neg]

/-- Quarter-period specialization at $t = 0$: evolving $|w, z\rangle$ for time $\pi/2$ produces
the two-site Schrödinger cat state
$\frac{e^{i\pi/4}}{\sqrt{2}}|w, z\rangle + \frac{e^{-i\pi/4}}{\sqrt{2}}|-w, -z\rangle$. -/
theorem evolvedCoherentState_pi_div_two (w z : ℂ) :
    evolvedCoherentState w z (Real.pi / 2) =
      (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        coherentState w z +
      (Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) / (Real.sqrt 2 : ℂ)) •
        coherentState (-w) (-z) := by
  have h := evolvedCoherentState_add_pi_div_two w z 0
  simpa [evolvedCoherentState_zero] using h

/-- Overlap between the two opposite coherent-state components of the cat state:
$\langle w, z | -w, -z \rangle = e^{-2(|w|^2 + |z|^2)}$. -/
theorem inner_coherentState_neg (w z : ℂ) :
    ⟪coherentState w z, coherentState (-w) (-z)⟫_ℂ =
      ((Real.exp (-2 * (‖w‖ ^ 2 + ‖z‖ ^ 2)) : ℝ) : ℂ) := by
  rw [inner_coherentState w z (-w) (-z), norm_neg, norm_neg, mul_neg, mul_neg,
    Complex.conj_mul', Complex.conj_mul', ofReal_exp]
  congr 1; push_cast; ring

/-- Non-degeneracy of the two-site cat state: for any nonzero $(w, z)$, the coherent states
$|w, z\rangle$ and $|-w, -z\rangle$ are distinct in `FockHilbert`. -/
theorem coherentState_ne_neg {w z : ℂ} (h : w ≠ 0 ∨ z ≠ 0) :
    coherentState w z ≠ coherentState (-w) (-z) := by
  intro heq
  have hinner := inner_coherentState_neg w z
  rw [← heq] at hinner
  have hself : ⟪coherentState w z, coherentState w z⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_coherentState]; norm_num
  rw [hself] at hinner
  have hexp : Real.exp (-2 * (‖w‖ ^ 2 + ‖z‖ ^ 2)) = Real.exp 0 := by
    rw [Real.exp_zero]
    exact ofReal_injective (by simpa using hinner.symm)
  have hzero : ‖w‖ ^ 2 + ‖z‖ ^ 2 = 0 := by
    have := Real.exp_injective hexp
    linarith
  rcases h with hw | hz
  · have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    nlinarith [sq_nonneg ‖z‖]
  · have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    nlinarith [sq_nonneg ‖w‖]

end Papers.arxiv_2605_04598
