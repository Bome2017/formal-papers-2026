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

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2605_04598.Eigenvectors
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Coherent States and Energy Measurement Statistics of the Dimer

This module formalizes Section V ("The Fock space and coherent states") of Berezowski, Sowa, and
Fransson, *"Two-site Bose-Hubbard hopping and Schrödinger cat states"* (`arXiv:2605.04598v1`).

We construct the two families of two-mode bosonic coherent states $|w, z\rangle_0$ and
$|w, z\rangle$ in `FockHilbert` via their homogeneous $k$-particle sectors, prove their
equivalence under the rotation $(w, z) \mapsto ((w + z)/\sqrt{2}, (w - z)/\sqrt{2})$, establish
their overlaps, unit normalization, annihilation-operator eigenvalue equations, and the
expectation value $\langle w, z | \mathcal{H} | w, z \rangle = |w|^2 - |z|^2$, and derive the
energy measurement probability distribution $\mathcal{P}(E = \alpha)$ for $\alpha \in \mathbb{Z}$
together with the erratum counterexample and repair for $\alpha < 0$.

## Main declarations

* `Papers.arxiv_2605_04598.coherentSector0`, `Papers.arxiv_2605_04598.coherentSector`,
  `Papers.arxiv_2605_04598.coherentSector_eq_coherentSector0`: homogeneous $k$-particle coherent
  sectors and their algebraic change-of-variables equivalence.
* `Papers.arxiv_2605_04598.coherentState0`, `Papers.arxiv_2605_04598.coherentState`,
  `Papers.arxiv_2605_04598.coherentState_eq_coherentState0`: Hilbert-space coherent states and
  their rotated-mode equivalence.
* `Papers.arxiv_2605_04598.inner_normalizedEigenvec_coherentState`,
  `Papers.arxiv_2605_04598.inner_coherentState`, `Papers.arxiv_2605_04598.norm_coherentState`:
  eigenbasis overlaps, coherent-state overlaps, and normalization.
* `Papers.arxiv_2605_04598.annihilCoord`, `Papers.arxiv_2605_04598.createCoord`,
  `Papers.arxiv_2605_04598.cCoord`, `Papers.arxiv_2605_04598.dCoord`,
  `Papers.arxiv_2605_04598.hoppingHCoord`, `Papers.arxiv_2605_04598.cCoord_coherentState`,
  `Papers.arxiv_2605_04598.dCoord_coherentState`,
  `Papers.arxiv_2605_04598.hoppingHCoherentState`,
  `Papers.arxiv_2605_04598.inner_coherentState_hoppingH`: coordinate realizations of bosonic
  operators on `FockHilbert`, annihilation eigenvalue equations, action of $\mathcal{H}$, and
  energy expectation value.
* `Papers.arxiv_2605_04598.energyProb`, `Papers.arxiv_2605_04598.energyProb_nonneg`,
  `Papers.arxiv_2605_04598.energyProb_neg_corrected`, `Papers.arxiv_2605_04598.tsum_energyProb`,
  `Papers.arxiv_2605_04598.erratum_energyProb_neg_counterexample`: energy measurement probability
  distribution, total probability, and counterexample/repair for the negative-energy formula.
-/

public section

namespace Papers.arxiv_2605_04598

open scoped Papers.arxiv_2605_04598 ENNReal BigOperators ComplexOrder InnerProductSpace
open Complex

/-! ## Homogeneous $k$-Particle Sectors of Coherent States -/

private lemma mul_apply_eq_comp (A B : Module.End ℂ FockCore) (v : FockCore) :
    (A * B) v = A (B v) := rfl

/-- The homogeneous $k$-particle sector of the unrotated coherent state $|u, v\rangle_0$
in the site basis $\hat{a}_2^\dagger, \hat{a}_3^\dagger$. -/
noncomputable def coherentSector0 (u v : ℂ) (k : ℕ) : FockCore :=
  ∑ α ∈ Finset.range (k + 1),
    (u ^ α * v ^ (k - α) / ((α.factorial * (k - α).factorial : ℕ) : ℂ)) •
      ((createOp 2 ^ α * createOp 3 ^ (k - α)) (ket 1))

lemma coherentSector0_def (u v : ℂ) (k : ℕ) :
    coherentSector0 u v k =
      ∑ α ∈ Finset.range (k + 1),
        (u ^ α * v ^ (k - α) / ((α.factorial * (k - α).factorial : ℕ) : ℂ)) •
          ((createOp 2 ^ α * createOp 3 ^ (k - α)) (ket 1)) := by rfl

/-- The homogeneous $k$-particle sector of the rotated coherent state $|w, z\rangle$
in the eigenbasis of $\mathcal{H}$. -/
noncomputable def coherentSector (w z : ℂ) (k : ℕ) : FockCore :=
  ∑ m ∈ Finset.range (k + 1),
    (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ)) • eigenvec k m

lemma coherentSector_def (w z : ℂ) (k : ℕ) :
    coherentSector w z k =
      ∑ m ∈ Finset.range (k + 1),
        (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ)) •
          eigenvec k m := by rfl

private lemma createOp_three_pow_ket_one (β : ℕ) :
    (createOp 3 ^ β) (ket 1) = ((Real.sqrt (β.factorial : ℝ) : ℝ) : ℂ) • dimerKet 0 β := by
  induction β with
  | zero => simp [dimerKet_zero_zero]
  | succ β ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, createOp_three_dimerKet, smul_smul,
      ← ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 3; rw [Nat.factorial_succ]; push_cast; ring

private lemma createOp_two_pow_dimerKet (α β : ℕ) :
    (createOp 2 ^ α) (dimerKet 0 β) = ((Real.sqrt (α.factorial : ℝ) : ℝ) : ℂ) • dimerKet α β := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, createOp_two_dimerKet, smul_smul,
      ← ofReal_mul, ← Real.sqrt_mul (by positivity)]
    congr 3; rw [Nat.factorial_succ]; push_cast; ring

/-- Action of $(\hat{a}_2^\dagger)^\alpha (\hat{a}_3^\dagger)^\beta$ on the vacuum $|1\rangle$. -/
theorem createOp_two_pow_three_pow_ket_one (α β : ℕ) :
    (createOp 2 ^ α * createOp 3 ^ β) (ket 1) =
      ((Real.sqrt (α.factorial * β.factorial : ℝ) : ℝ) : ℂ) • dimerKet α β := by
  rw [mul_apply_eq_comp, createOp_three_pow_ket_one, map_smul, createOp_two_pow_dimerKet,
    smul_smul, ← ofReal_mul, ← Real.sqrt_mul (by positivity), mul_comm]

/-- Expansion of `coherentSector0 u v k` in the orthonormal $k$-particle basis
$\{|2^\alpha 3^{k-\alpha}\rangle\}_{\alpha=0}^k$. -/
theorem coherentSector0_eq_sum_dimerKet (u v : ℂ) (k : ℕ) :
    coherentSector0 u v k =
      ∑ α ∈ Finset.range (k + 1),
        (u ^ α * v ^ (k - α) /
          ((Real.sqrt (α.factorial * (k - α).factorial : ℝ) : ℝ) : ℂ)) •
          dimerKet α (k - α) := by
  rw [coherentSector0_def]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [createOp_two_pow_three_pow_ket_one, smul_smul]; congr 1
  have hpos : (0 : ℝ) < (α.factorial : ℝ) * ((k - α).factorial : ℝ) := by positivity
  have hsq : ((Real.sqrt (α.factorial * (k - α).factorial : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (α.factorial * (k - α).factorial : ℝ) : ℝ) : ℂ) =
      ((α.factorial * (k - α).factorial : ℕ) : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  have hne : ((Real.sqrt (α.factorial * (k - α).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  rw [← hsq]; field_simp [hne]

/-- Every unrotated coherent sector `coherentSector0 u v k` lies in $\mathbb{H}^{\odot k}$. -/
theorem coherentSector0_mem_dimerSubspace (u v : ℂ) (k : ℕ) :
    coherentSector0 u v k ∈ dimerSubspace k := by
  rw [coherentSector0_eq_sum_dimerKet]
  exact Submodule.sum_mem _ fun α hα =>
    Submodule.smul_mem _ _ (dimerKet_mem_dimerSubspace (Nat.le_of_lt_succ (Finset.mem_range.mp hα)))

/-- Every rotated coherent sector `coherentSector w z k` lies in $\mathbb{H}^{\odot k}$. -/
theorem coherentSector_mem_dimerSubspace (w z : ℂ) (k : ℕ) :
    coherentSector w z k ∈ dimerSubspace k := by
  rw [coherentSector_def]
  exact Submodule.sum_mem _ fun m hm =>
    Submodule.smul_mem _ _ (eigenvec_mem_dimerSubspace k m
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))

private lemma smul_pow_end (c : ℂ) (T : Module.End ℂ FockCore) (n : ℕ) :
    (c • T) ^ n = (c ^ n) • T ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, smul_mul_smul_comm]

private lemma inv_fact_smul_add_pow {A B : Module.End ℂ FockCore} (hAB : Commute A B)
    (u v : ℂ) (k : ℕ) :
    ((k.factorial : ℂ)⁻¹) • ((u • A + v • B) ^ k) (ket 1) =
      ∑ m ∈ Finset.range (k + 1),
        (u ^ m * v ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ)) •
          ((A ^ m * B ^ (k - m)) (ket 1)) := by
  have hcomm : Commute (u • A) (v • B) := by
    change (u • A) * (v • B) = (v • B) * (u • A)
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm u v, hAB.eq]
  rw [hcomm.add_pow, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [smul_pow_end, smul_pow_end, smul_mul_smul_comm, mul_apply_eq_comp, LinearMap.smul_apply,
    show ((k.choose m : Module.End ℂ FockCore)) (ket 1) = ((k.choose m : ℕ) : ℂ) • ket 1 by
      rw [← nsmul_one, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ]; rfl,
    map_smul, smul_smul, smul_smul]
  congr 1
  have hchoose : ((k.choose m : ℕ) : ℂ) * ((m.factorial : ℂ) * ((k - m).factorial : ℂ)) =
      (k.factorial : ℂ) := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - m)).ne'
  push_cast
  field_simp [hfac_ne, hm_ne, hkm_ne]
  linear_combination (u ^ m * v ^ (k - m)) * hchoose

private lemma smul_cDagOp_add_smul_dDagOp (w z : ℂ) :
    w • cDagOp + z • dDagOp =
      ((w + z) / (Real.sqrt 2 : ℂ)) • createOp 2 +
        ((w - z) / (Real.sqrt 2 : ℂ)) • createOp 3 := by
  refine LinearMap.ext fun x => ?_
  simp only [cDagOp_def, dDagOp_def, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
  rw [show ((w + z) / (Real.sqrt 2 : ℂ)) = w * ((Real.sqrt 2 : ℂ)⁻¹) + z * ((Real.sqrt 2 : ℂ)⁻¹)
      by ring,
    show ((w - z) / (Real.sqrt 2 : ℂ)) = w * ((Real.sqrt 2 : ℂ)⁻¹) - z * ((Real.sqrt 2 : ℂ)⁻¹)
      by ring,
    add_smul, sub_smul]
  abel

/-- Algebraic change-of-variables equivalence per $k$-particle sector: the rotated sector
`coherentSector w z k` coincides with the unrotated sector at $((w+z)/\sqrt{2}, (w-z)/\sqrt{2})$. -/
theorem coherentSector_eq_coherentSector0 (w z : ℂ) (k : ℕ) :
    coherentSector w z k =
      coherentSector0 ((w + z) / (Real.sqrt 2 : ℂ)) ((w - z) / (Real.sqrt 2 : ℂ)) k := by
  have h1 : coherentSector w z k =
      ((k.factorial : ℂ)⁻¹) • ((w • cDagOp + z • dDagOp) ^ k) (ket 1) := by
    rw [inv_fact_smul_add_pow cDagOp_dDagOp_mul_comm, coherentSector_def]
    exact Finset.sum_congr rfl fun m _ => by rw [eigenvec_def, dimerKet_zero_zero]
  have h2 : coherentSector0 ((w + z) / (Real.sqrt 2 : ℂ)) ((w - z) / (Real.sqrt 2 : ℂ)) k =
      ((k.factorial : ℂ)⁻¹) •
        ((((w + z) / (Real.sqrt 2 : ℂ)) • createOp 2 +
          ((w - z) / (Real.sqrt 2 : ℂ)) • createOp 3) ^ k) (ket 1) := by
    rw [inv_fact_smul_add_pow (createOp_mul_comm 2 3), coherentSector0_def]
  rw [h1, h2, smul_cDagOp_add_smul_dDagOp]

private lemma inner_sum_eigenvec (k : ℕ) (a b : ℕ → ℂ) :
    ⟪toHilbert (∑ m ∈ Finset.range (k + 1), a m • eigenvec k m),
      toHilbert (∑ m ∈ Finset.range (k + 1), b m • eigenvec k m)⟫_ℂ =
      ∑ m ∈ Finset.range (k + 1),
        starRingEnd ℂ (a m) * b m * ((m.factorial * (k - m).factorial : ℕ) : ℂ) := by
  rw [map_sum, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_eigenvec k m k m hmk hmk]
    simp [mul_assoc]
  · intro m' hm' hm'm
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_eigenvec k m k m' hmk (Nat.le_of_lt_succ (Finset.mem_range.mp hm'))]
    simp [hm'm.symm]
  · intro hnm; exact False.elim (hnm hm)

private lemma norm_sq_sum_eigenvec (k : ℕ) (a : ℕ → ℂ) :
    ‖toHilbert (∑ m ∈ Finset.range (k + 1), a m • eigenvec k m)‖ ^ 2 =
      ∑ m ∈ Finset.range (k + 1), ‖a m‖ ^ 2 * ((m.factorial * (k - m).factorial : ℕ) : ℝ) := by
  have h := inner_sum_eigenvec k a a
  have hself : ((‖toHilbert (∑ m ∈ Finset.range (k + 1), a m • eigenvec k m)‖ ^ 2 : ℝ) : ℂ) =
      ⟪toHilbert (∑ m ∈ Finset.range (k + 1), a m • eigenvec k m),
        toHilbert (∑ m ∈ Finset.range (k + 1), a m • eigenvec k m)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h] at hself
  apply ofReal_injective
  rw [hself, ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_mul']; push_cast; rfl

private lemma inner_coherentSector (w₁ z₁ w₂ z₂ : ℂ) (k k' : ℕ) :
    ⟪toHilbert (coherentSector w₁ z₁ k), toHilbert (coherentSector w₂ z₂ k')⟫_ℂ =
      if k = k' then
        (starRingEnd ℂ w₁ * w₂ + starRingEnd ℂ z₁ * z₂) ^ k / (k.factorial : ℂ)
      else 0 := by
  by_cases hkk' : k = k'
  · subst hkk'
    rw [ite_eq_left rfl, coherentSector_def, coherentSector_def, inner_sum_eigenvec, add_pow,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simp only [map_div₀, map_mul, map_pow, map_natCast, mul_pow]
    have hchoose : ((k.choose m : ℕ) : ℂ) * ((m.factorial : ℂ) * ((k - m).factorial : ℂ)) =
        (k.factorial : ℂ) := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - m)).ne'
    push_cast
    field_simp [hfac_ne, hm_ne, hkm_ne]
    linear_combination
      -((starRingEnd ℂ w₁) ^ m * (starRingEnd ℂ z₁) ^ (k - m) * w₂ ^ m * z₂ ^ (k - m)) * hchoose
  · rw [ite_eq_right hkk']
    exact inner_eq_zero_of_mem_dimerSubspace hkk'
      (coherentSector_mem_dimerSubspace w₁ z₁ k) (coherentSector_mem_dimerSubspace w₂ z₂ k')

/-- Squared norm of the $k$-particle coherent sector `coherentSector w z k`. -/
theorem norm_sq_coherentSector (w z : ℂ) (k : ℕ) :
    ‖toHilbert (coherentSector w z k)‖ ^ 2 = (‖w‖ ^ 2 + ‖z‖ ^ 2) ^ k / (k.factorial : ℝ) := by
  have h := inner_coherentSector w z w z k k
  rw [ite_eq_left rfl, Complex.conj_mul', Complex.conj_mul'] at h
  apply ofReal_injective
  have hself : ((‖toHilbert (coherentSector w z k)‖ ^ 2 : ℝ) : ℂ) =
      ⟪toHilbert (coherentSector w z k), toHilbert (coherentSector w z k)⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hself, h]
  push_cast; rfl

private lemma summable_mul_sqrt_pow_div_factorial {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) :
    Summable (fun k : ℕ => C ^ k * Real.sqrt (R ^ k / (k.factorial : ℝ))) := by
  have hgeom : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hexp : Summable (fun k : ℕ => (2 * C ^ 2 * R) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (2 * C ^ 2 * R)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hgeom.add hexp)
  have h1 : C ^ k * Real.sqrt (R ^ k / (k.factorial : ℝ)) =
      ((2 : ℝ)⁻¹) ^ k * Real.sqrt ((4 * C ^ 2 * R) ^ k / (k.factorial : ℝ)) := by
    rw [← Real.sqrt_sq (pow_nonneg hC k),
      ← Real.sqrt_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; rw [← mul_div_assoc, ← mul_div_assoc]
    congr 1; rw [← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1; ring
  have hsq : Real.sqrt ((4 * C ^ 2 * R) ^ k / (k.factorial : ℝ)) ≤
      1 + (4 * C ^ 2 * R) ^ k / (k.factorial : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [div_nonneg (pow_nonneg (by positivity :
      0 ≤ 4 * C ^ 2 * R) k) (Nat.cast_nonneg (α := ℝ) k.factorial)]
  rw [h1]
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  rw [mul_add, mul_one, ← mul_div_assoc, ← mul_pow]; congr 2; ring

/-- The series of rotated $k$-particle coherent sectors is absolutely summable in `FockHilbert`. -/
theorem summable_coherentSector (w z : ℂ) :
    Summable (fun k : ℕ => toHilbert (coherentSector w z k)) := by
  refine Summable.of_norm ?_
  have hnorm : ∀ k : ℕ, ‖toHilbert (coherentSector w z k)‖ =
      1 ^ k * Real.sqrt ((‖w‖ ^ 2 + ‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := fun k => by
    rw [one_pow, one_mul, ← norm_sq_coherentSector w z k, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm]
  exact summable_mul_sqrt_pow_div_factorial (by positivity) (by norm_num)

/-- The series of unrotated $k$-particle coherent sectors is absolutely summable in
`FockHilbert`. -/
theorem summable_coherentSector0 (u v : ℂ) :
    Summable (fun k : ℕ => toHilbert (coherentSector0 u v k)) := by
  have heq : ∀ k : ℕ, coherentSector0 u v k =
      coherentSector ((u + v) / (Real.sqrt 2 : ℂ)) ((u - v) / (Real.sqrt 2 : ℂ)) k := fun k => by
    rw [coherentSector_eq_coherentSector0]
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    congr 1 <;> (field_simp [hsqrt2]; rw [hsq]; ring)
  simp_rw [heq]
  exact summable_coherentSector _ _

/-! ## Coherent States in `FockHilbert`, Equivalence, Overlaps, and Normalization -/

/-- The normalization prefactor $e^{-(|w|^2 + |z|^2)/2}$ of the two-mode coherent state. -/
noncomputable def coherentPrefactor (w z : ℂ) : ℂ :=
  ((Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2) / 2) : ℝ) : ℂ)

lemma coherentPrefactor_def (w z : ℂ) :
    coherentPrefactor w z = ((Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2) / 2) : ℝ) : ℂ) := by rfl

/-- The unrotated coherent state $|u, v\rangle_0 \in \mathrm{FockHilbert}$. -/
noncomputable def coherentState0 (u v : ℂ) : FockHilbert :=
  coherentPrefactor u v • ∑' k : ℕ, toHilbert (coherentSector0 u v k)

lemma coherentState0_def (u v : ℂ) :
    coherentState0 u v =
      coherentPrefactor u v • ∑' k : ℕ, toHilbert (coherentSector0 u v k) := by rfl

/-- The rotated coherent state $|w, z\rangle \in \mathrm{FockHilbert}$. -/
noncomputable def coherentState (w z : ℂ) : FockHilbert :=
  coherentPrefactor w z • ∑' k : ℕ, toHilbert (coherentSector w z k)

lemma coherentState_def (w z : ℂ) :
    coherentState w z =
      coherentPrefactor w z • ∑' k : ℕ, toHilbert (coherentSector w z k) := by rfl

/-- Series expansion of `coherentState w z` over homogeneous $k$-particle sectors. -/
theorem hasSum_coherentState (w z : ℂ) :
    HasSum (fun k : ℕ => coherentPrefactor w z • toHilbert (coherentSector w z k))
      (coherentState w z) := by
  rw [coherentState_def]
  exact (summable_coherentSector w z).hasSum.const_smul (coherentPrefactor w z)

/-- Equivalence of the rotated and unrotated coherent states:
$|w, z\rangle = |(w + z)/\sqrt{2}, (w - z)/\sqrt{2}\rangle_0$. -/
theorem coherentState_eq_coherentState0 (w z : ℂ) :
    coherentState w z =
      coherentState0 ((w + z) / (Real.sqrt 2 : ℂ)) ((w - z) / (Real.sqrt 2 : ℂ)) := by
  rw [coherentState_def, coherentState0_def]
  have hnorm :
      ‖(w + z) / (Real.sqrt 2 : ℂ)‖ ^ 2 + ‖(w - z) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
        ‖w‖ ^ 2 + ‖z‖ ^ 2 := by
    rw [norm_div, norm_div, div_pow, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      ← add_div]
    have hpar := parallelogram_law_with_norm (𝕜 := ℝ) w z
    linarith
  rw [show coherentPrefactor w z =
      coherentPrefactor ((w + z) / (Real.sqrt 2 : ℂ)) ((w - z) / (Real.sqrt 2 : ℂ)) by
    rw [coherentPrefactor_def, coherentPrefactor_def, hnorm]]
  exact congr_arg _
    (tsum_congr fun k => congr_arg toHilbert (coherentSector_eq_coherentSector0 w z k))

/-- Overlap of the normalized eigenstate `normalizedEigenvec k m` with `coherentState w z`. -/
theorem inner_normalizedEigenvec_coherentState (w z : ℂ) (k m : ℕ) (hm : m ≤ k) :
    ⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ =
      coherentPrefactor w z *
        (w ^ m * z ^ (k - m) /
          ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ)) := by
  have hhas := (hasSum_coherentState w z).map (innerSL ℂ (toHilbert (normalizedEigenvec k m)))
    (innerSL ℂ (toHilbert (normalizedEigenvec k m))).continuous
  change HasSum (fun k' : ℕ =>
      ⟪toHilbert (normalizedEigenvec k m),
        coherentPrefactor w z • toHilbert (coherentSector w z k')⟫_ℂ)
    ⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ at hhas
  rw [← hhas.tsum_eq, tsum_eq_single k]
  · rw [inner_smul_right, coherentSector_def, map_sum, inner_sum, Finset.sum_eq_single m]
    · rw [map_smul, inner_smul_right, normalizedEigenvec_def, map_smul, inner_smul_left,
        inner_eigenvec k m k m hm hm, ite_eq_left ⟨rfl, rfl⟩, map_inv₀, conj_ofReal]
      have hpos : (0 : ℝ) < (m.factorial : ℝ) * ((k - m).factorial : ℝ) := by positivity
      have hsq : ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) =
          ((m.factorial * (k - m).factorial : ℕ) : ℂ) := by
        rw [← ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
      have hne : ((Real.sqrt (m.factorial * (k - m).factorial : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      have hden_ne : ((m.factorial * (k - m).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (k - m))).ne'
      rw [← hsq]; field_simp [hne, hden_ne]
    · intro m' hm' hm'm
      rw [map_smul, inner_smul_right, normalizedEigenvec_def, map_smul, inner_smul_left,
        inner_eigenvec k m k m' hm (Nat.le_of_lt_succ (Finset.mem_range.mp hm'))]
      simp [hm'm.symm]
    · intro hnm; exact False.elim (hnm (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  · intro k' hk'
    rw [inner_smul_right,
      inner_eq_zero_of_mem_dimerSubspace hk'.symm
        (normalizedEigenvec_mem_dimerSubspace k m hm)
        (coherentSector_mem_dimerSubspace w z k'),
      mul_zero]

private lemma inner_tsum_left {f : ℕ → FockHilbert} (hf : Summable f) (y : FockHilbert) :
    ⟪∑' k, f k, y⟫_ℂ = ∑' k, ⟪f k, y⟫_ℂ := by
  have h1 := (hf.hasSum.map (innerSL ℂ y) (innerSL ℂ y).continuous).tsum_eq
  change ∑' k, ⟪y, f k⟫_ℂ = ⟪y, ∑' k, f k⟫_ℂ at h1
  rw [← inner_conj_symm (∑' k, f k) y, ← h1, Complex.conj_tsum]
  exact tsum_congr fun k => inner_conj_symm (f k) y

private lemma inner_tsum_right (x : FockHilbert) {g : ℕ → FockHilbert} (hg : Summable g) :
    ⟪x, ∑' k, g k⟫_ℂ = ∑' k, ⟪x, g k⟫_ℂ :=
  ((hg.hasSum.map (innerSL ℂ x) (innerSL ℂ x).continuous).tsum_eq).symm

/-- Exact overlap of two coherent states $|w_1, z_1\rangle$ and $|w_2, z_2\rangle$. -/
theorem inner_coherentState (w₁ z₁ w₂ z₂ : ℂ) :
    ⟪coherentState w₁ z₁, coherentState w₂ z₂⟫_ℂ =
      Complex.exp (-((‖w₁‖ ^ 2 + ‖z₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖z₂‖ ^ 2 : ℝ) : ℂ) / 2 +
        starRingEnd ℂ w₁ * w₂ + starRingEnd ℂ z₁ * z₂) := by
  rw [coherentState_def, coherentState_def, inner_smul_left, inner_smul_right,
    inner_tsum_left (summable_coherentSector w₁ z₁)]
  have hterm : ∀ k : ℕ,
      ⟪toHilbert (coherentSector w₁ z₁ k),
        ∑' k', toHilbert (coherentSector w₂ z₂ k')⟫_ℂ =
        (starRingEnd ℂ w₁ * w₂ + starRingEnd ℂ z₁ * z₂) ^ k / (k.factorial : ℂ) := fun k => by
    rw [inner_tsum_right _ (summable_coherentSector w₂ z₂), tsum_eq_single k]
    · rw [inner_coherentSector, ite_eq_left rfl]
    · intro k' hk'; rw [inner_coherentSector, ite_eq_right hk'.symm]
  simp_rw [hterm]
  have hexp : (∑' k : ℕ, (starRingEnd ℂ w₁ * w₂ + starRingEnd ℂ z₁ * z₂) ^ k / (k.factorial : ℂ)) =
      Complex.exp (starRingEnd ℂ w₁ * w₂ + starRingEnd ℂ z₁ * z₂) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [hexp, coherentPrefactor_def, coherentPrefactor_def, conj_ofReal, ← mul_assoc,
    ← ofReal_mul, ← Real.exp_add, ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Every coherent state `coherentState w z` has unit norm in `FockHilbert`. -/
theorem norm_coherentState (w z : ℂ) : ‖coherentState w z‖ = 1 := by
  have h := inner_coherentState w z w z
  have hself : ((‖coherentState w z‖ ^ 2 : ℝ) : ℂ) = ⟪coherentState w z, coherentState w z⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h, Complex.conj_mul', Complex.conj_mul'] at hself
  have hexp0 : -((‖w‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2 + ‖z‖ ^ 2 : ℝ) : ℂ) / 2 +
      (‖w‖ : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 = 0 := by push_cast; ring
  rw [hexp0, Complex.exp_zero] at hself
  have hsq : ‖coherentState w z‖ ^ 2 = 1 := ofReal_injective (by simpa using hself)
  nlinarith [norm_nonneg (coherentState w z)]

/-! ## Coordinate Actions, Annihilation Eigenvalue Equations, and $\mathcal{H}|w, z\rangle$ -/

/-- Formal coordinate action of the site annihilation operator $\hat{a}_p$ on `ℕ+ → ℂ`. -/
noncomputable def annihilCoord (p : ℕ) (ψ : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  if hp : 0 < p then
    ((Real.sqrt ((padicValNat p n : ℝ) + 1) : ℝ) : ℂ) *
      ψ (mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp))
  else 0

lemma annihilCoord_def (p : ℕ) (ψ : ℕ+ → ℂ) (n : ℕ+) :
    annihilCoord p ψ n =
      if hp : 0 < p then
        ((Real.sqrt ((padicValNat p n : ℝ) + 1) : ℝ) : ℂ) *
          ψ (mkPNat ((n : ℕ) * p) (Nat.mul_pos n.pos hp))
      else 0 := by rfl

/-- Formal coordinate action of the site creation operator $\hat{a}_p^\dagger$ on `ℕ+ → ℂ`. -/
noncomputable def createCoord (p : ℕ) (ψ : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  if h : p ∣ (n : ℕ) ∧ 0 < p then
    ((Real.sqrt (padicValNat p n : ℝ) : ℝ) : ℂ) *
      ψ (mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos h.1) h.2))
  else 0

lemma createCoord_def (p : ℕ) (ψ : ℕ+ → ℂ) (n : ℕ+) :
    createCoord p ψ n =
      if h : p ∣ (n : ℕ) ∧ 0 < p then
        ((Real.sqrt (padicValNat p n : ℝ) : ℝ) : ℂ) *
          ψ (mkPNat ((n : ℕ) / p) (Nat.div_pos (Nat.le_of_dvd n.pos h.1) h.2))
      else 0 := by rfl

/-- Formal coordinate action of $\hat{c} = (\hat{a}_2 + \hat{a}_3)/\sqrt{2}$ on `ℕ+ → ℂ`. -/
noncomputable def cCoord (ψ : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) * (annihilCoord 2 ψ n + annihilCoord 3 ψ n)

lemma cCoord_def (ψ : ℕ+ → ℂ) (n : ℕ+) :
    cCoord ψ n = ((Real.sqrt 2 : ℂ)⁻¹) * (annihilCoord 2 ψ n + annihilCoord 3 ψ n) := by rfl

/-- Formal coordinate action of $\hat{d} = (\hat{a}_2 - \hat{a}_3)/\sqrt{2}$ on `ℕ+ → ℂ`. -/
noncomputable def dCoord (ψ : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) * (annihilCoord 2 ψ n - annihilCoord 3 ψ n)

lemma dCoord_def (ψ : ℕ+ → ℂ) (n : ℕ+) :
    dCoord ψ n = ((Real.sqrt 2 : ℂ)⁻¹) * (annihilCoord 2 ψ n - annihilCoord 3 ψ n) := by rfl

/-- Formal coordinate action of $\mathcal{H} = \hat{a}_2^\dagger \hat{a}_3 +
\hat{a}_3^\dagger \hat{a}_2$ on `ℕ+ → ℂ`. -/
noncomputable def hoppingHCoord (ψ : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  createCoord 2 (annihilCoord 3 ψ) n + createCoord 3 (annihilCoord 2 ψ) n

lemma hoppingHCoord_def (ψ : ℕ+ → ℂ) (n : ℕ+) :
    hoppingHCoord ψ n =
      createCoord 2 (annihilCoord 3 ψ) n + createCoord 3 (annihilCoord 2 ψ) n := by rfl

/-- `annihilCoord p` agrees with `annihilOp p` on `FockCore`. -/
theorem annihilCoord_toHilbert (p : ℕ) [Fact p.Prime] (u : FockCore) (n : ℕ+) :
    annihilCoord p (toHilbert u) n = (toHilbert (annihilOp p u) : ℕ+ → ℂ) n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [annihilCoord_def, dite_eq_left hp]
  conv_rhs =>
    rw [toHilbert_apply, ← inner_ketHilbert_toHilbert, ← toHilbert_ket, ← inner_createOp_left,
      createOp_ket_of_pos hp, map_smul, inner_smul_left, conj_ofReal, toHilbert_ket,
      inner_ketHilbert_toHilbert]
  rw [toHilbert_apply]

/-- `createCoord p` agrees with `createOp p` on `FockCore`. -/
theorem createCoord_toHilbert (p : ℕ) [Fact p.Prime] (u : FockCore) (n : ℕ+) :
    createCoord p (toHilbert u) n = (toHilbert (createOp p u) : ℕ+ → ℂ) n := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [createCoord_def]
  conv_rhs =>
    rw [toHilbert_apply, ← inner_ketHilbert_toHilbert, ← toHilbert_ket, ← inner_annihilOp_left]
  by_cases hdvd : p ∣ (n : ℕ)
  · rw [dite_eq_left ⟨hdvd, hp⟩, annihilOp_ket_of_dvd hp n hdvd, map_smul, inner_smul_left,
      conj_ofReal, toHilbert_ket, inner_ketHilbert_toHilbert, toHilbert_apply]
  · rw [dite_eq_right (fun h => hdvd h.1), annihilOp_ket_of_not_dvd p n hdvd, map_zero,
      inner_zero_left]

/-- `cCoord` agrees with `cOp` on `FockCore`. -/
theorem cCoord_toHilbert (u : FockCore) (n : ℕ+) :
    cCoord (toHilbert u) n = (toHilbert (cOp u) : ℕ+ → ℂ) n := by
  rw [cCoord_def, annihilCoord_toHilbert 2, annihilCoord_toHilbert 3, toHilbert_apply,
    toHilbert_apply, toHilbert_apply, cOp_def, LinearMap.smul_apply, LinearMap.add_apply]
  simp; ring

/-- `dCoord` agrees with `dOp` on `FockCore`. -/
theorem dCoord_toHilbert (u : FockCore) (n : ℕ+) :
    dCoord (toHilbert u) n = (toHilbert (dOp u) : ℕ+ → ℂ) n := by
  rw [dCoord_def, annihilCoord_toHilbert 2, annihilCoord_toHilbert 3, toHilbert_apply,
    toHilbert_apply, toHilbert_apply, dOp_def, LinearMap.smul_apply, LinearMap.sub_apply]
  simp

/-- `hoppingHCoord` agrees with `hoppingH` on `FockCore`. -/
theorem hoppingHCoord_toHilbert (u : FockCore) (n : ℕ+) :
    hoppingHCoord (toHilbert u) n = (toHilbert (hoppingH u) : ℕ+ → ℂ) n := by
  have h2 : annihilCoord 2 (toHilbert u) = (toHilbert (annihilOp 2 u) : ℕ+ → ℂ) :=
    funext (annihilCoord_toHilbert 2 u)
  have h3 : annihilCoord 3 (toHilbert u) = (toHilbert (annihilOp 3 u) : ℕ+ → ℂ) :=
    funext (annihilCoord_toHilbert 3 u)
  rw [hoppingHCoord_def, h2, h3, createCoord_toHilbert 2, createCoord_toHilbert 3,
    toHilbert_apply, toHilbert_apply, toHilbert_apply, hoppingH_def, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp]
  simp

/-- Action of $\hat{c}$ on the vacuum coherent sector `coherentSector w z 0`. -/
theorem cOp_coherentSector_zero (w z : ℂ) : cOp (coherentSector w z 0) = 0 := by
  rw [coherentSector_def]; simp [eigenvec_def, dimerKet_zero_zero]

/-- Sector-lowering action of $\hat{c}$ on `coherentSector w z (k + 1)`. -/
theorem cOp_coherentSector (w z : ℂ) (k : ℕ) :
    cOp (coherentSector w z (k + 1)) = w • coherentSector w z k := by
  rw [coherentSector_def, coherentSector_def, map_sum, Finset.sum_range_succ', map_smul,
    cOp_eigenvec (k + 1) 0 (Nat.zero_le _), ite_eq_left rfl, smul_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_smul, cOp_eigenvec (k + 1) (m + 1) (Nat.succ_le_succ hmk),
    ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, Nat.add_sub_cancel, smul_smul,
    smul_smul]
  congr 1
  rw [Nat.add_sub_add_right, pow_succ', Nat.factorial_succ]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - m)).ne'
  push_cast; field_simp [hm1, hm_ne, hkm_ne]

/-- Action of $\hat{d}$ on the vacuum coherent sector `coherentSector w z 0`. -/
theorem dOp_coherentSector_zero (w z : ℂ) : dOp (coherentSector w z 0) = 0 := by
  rw [coherentSector_def]; simp [eigenvec_def, dimerKet_zero_zero]

/-- Sector-lowering action of $\hat{d}$ on `coherentSector w z (k + 1)`. -/
theorem dOp_coherentSector (w z : ℂ) (k : ℕ) :
    dOp (coherentSector w z (k + 1)) = z • coherentSector w z k := by
  rw [coherentSector_def, coherentSector_def, map_sum, Finset.sum_range_succ, map_smul,
    dOp_eigenvec (k + 1) (k + 1) le_rfl, ite_eq_left rfl, smul_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [map_smul, dOp_eigenvec (k + 1) m (Nat.le_succ_of_le hmk),
    ite_eq_right (by omega : m ≠ k + 1), Nat.add_sub_cancel, smul_smul, smul_smul]
  congr 1
  rw [Nat.sub_add_comm hmk, pow_succ', Nat.factorial_succ]
  have hkm1 : ((k - m + 1 : ℕ) : ℂ) ≠ 0 := by positivity
  have hm_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hkm_ne : ((k - m).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k - m)).ne'
  push_cast; field_simp [hkm1, hm_ne, hkm_ne]

private lemma hasSum_coord_eval {f : ℕ → FockHilbert} {S : FockHilbert}
    (hf : HasSum f S) (n : ℕ+) :
    HasSum (fun k => (f k : ℕ+ → ℂ) n) ((S : ℕ+ → ℂ) n) := by
  have h := hf.map (innerSL ℂ (ketHilbert n)) (innerSL ℂ (ketHilbert n)).continuous
  have h1 : ∀ ψ : FockHilbert, innerSL ℂ (ketHilbert n) ψ = (ψ : ℕ+ → ℂ) n := fun ψ => by
    change ⟪ketHilbert n, ψ⟫_ℂ = (ψ : ℕ+ → ℂ) n
    rw [ketHilbert_def, lp.inner_single_left]; simp
  simpa only [Function.comp_def, h1] using h

private lemma hasSum_annihilCoord {f : ℕ → FockHilbert} {S : FockHilbert}
    (hf : HasSum f S) (p : ℕ) (n : ℕ+) :
    HasSum (fun k => annihilCoord p (f k : ℕ+ → ℂ) n) (annihilCoord p (S : ℕ+ → ℂ) n) := by
  simp only [annihilCoord_def]
  split_ifs with hp
  · exact (hasSum_coord_eval hf _).mul_left _
  · exact hasSum_zero

private lemma hasSum_createCoord_of_hasSum {g : ℕ → ℕ+ → ℂ} {T : ℕ+ → ℂ}
    (hg : ∀ m : ℕ+, HasSum (fun k => g k m) (T m)) (p : ℕ) (n : ℕ+) :
    HasSum (fun k => createCoord p (g k) n) (createCoord p T n) := by
  simp only [createCoord_def]
  split_ifs with h
  · exact (hg _).mul_left _
  · exact hasSum_zero

/-- Annihilation eigenvalue equation $\hat{c}|w, z\rangle = w |w, z\rangle$ in `FockHilbert`. -/
theorem cCoord_coherentState (w z : ℂ) (n : ℕ+) :
    cCoord (coherentState w z : ℕ+ → ℂ) n = (w • coherentState w z : FockHilbert) n := by
  have hsum := hasSum_coherentState w z
  have hc : HasSum (fun k => cCoord ((coherentPrefactor w z • toHilbert (coherentSector w z k) :
      FockHilbert) : ℕ+ → ℂ) n) (cCoord (coherentState w z : ℕ+ → ℂ) n) := by
    simp only [cCoord_def]
    exact ((hasSum_annihilCoord hsum 2 n).add (hasSum_annihilCoord hsum 3 n)).mul_left _
  have hterm : ∀ k : ℕ,
      cCoord ((coherentPrefactor w z • toHilbert (coherentSector w z k) : FockHilbert) : ℕ+ → ℂ) n =
        coherentPrefactor w z * (toHilbert (cOp (coherentSector w z k)) : ℕ+ → ℂ) n := fun k => by
    rw [← map_smul, cCoord_toHilbert, map_smul, map_smul]; rfl
  simp_rw [hterm] at hc
  rw [← hasSum_nat_add_iff' 1] at hc
  have hshift : HasSum (fun k => coherentPrefactor w z *
      (toHilbert (cOp (coherentSector w z (k + 1))) : ℕ+ → ℂ) n)
      (cCoord (coherentState w z : ℕ+ → ℂ) n) := by
    simpa [cOp_coherentSector_zero] using hc
  refine (hshift.congr_fun fun k => ?_).unique (hasSum_coord_eval (hsum.const_smul w) n)
  rw [cOp_coherentSector, map_smul, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Annihilation eigenvalue equation $\hat{d}|w, z\rangle = z |w, z\rangle$ in `FockHilbert`. -/
theorem dCoord_coherentState (w z : ℂ) (n : ℕ+) :
    dCoord (coherentState w z : ℕ+ → ℂ) n = (z • coherentState w z : FockHilbert) n := by
  have hsum := hasSum_coherentState w z
  have hd : HasSum (fun k => dCoord ((coherentPrefactor w z • toHilbert (coherentSector w z k) :
      FockHilbert) : ℕ+ → ℂ) n) (dCoord (coherentState w z : ℕ+ → ℂ) n) := by
    simp only [dCoord_def]
    exact ((hasSum_annihilCoord hsum 2 n).sub (hasSum_annihilCoord hsum 3 n)).mul_left _
  have hterm : ∀ k : ℕ,
      dCoord ((coherentPrefactor w z • toHilbert (coherentSector w z k) : FockHilbert) : ℕ+ → ℂ) n =
        coherentPrefactor w z * (toHilbert (dOp (coherentSector w z k)) : ℕ+ → ℂ) n := fun k => by
    rw [← map_smul, dCoord_toHilbert, map_smul, map_smul]; rfl
  simp_rw [hterm] at hd
  rw [← hasSum_nat_add_iff' 1] at hd
  have hshift : HasSum (fun k => coherentPrefactor w z *
      (toHilbert (dOp (coherentSector w z (k + 1))) : ℕ+ → ℂ) n)
      (dCoord (coherentState w z : ℕ+ → ℂ) n) := by
    simpa [dOp_coherentSector_zero] using hd
  refine (hshift.congr_fun fun k => ?_).unique (hasSum_coord_eval (hsum.const_smul z) n)
  rw [dOp_coherentSector, map_smul, lp.coeFn_smul, lp.coeFn_smul, lp.coeFn_smul]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma hoppingH_coherentSector (w z : ℂ) (k : ℕ) :
    hoppingH (coherentSector w z k) =
      ∑ m ∈ Finset.range (k + 1),
        (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ) *
          (-(k : ℂ) + 2 * (m : ℂ))) • eigenvec k m := by
  rw [coherentSector_def, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, hoppingH_eigenvec k m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)), smul_smul]

private lemma norm_hoppingH_coherentSector_le (w z : ℂ) (k : ℕ) :
    ‖toHilbert (hoppingH (coherentSector w z k))‖ ≤
      (k : ℝ) * ‖toHilbert (coherentSector w z k)‖ := by
  have hsq : ‖toHilbert (hoppingH (coherentSector w z k))‖ ^ 2 ≤
      ((k : ℝ) * ‖toHilbert (coherentSector w z k)‖) ^ 2 := by
    rw [hoppingH_coherentSector, norm_sq_sum_eigenvec, mul_pow, coherentSector_def,
      norm_sq_sum_eigenvec, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmk : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    have hreal : ‖-(k : ℂ) + 2 * (m : ℂ)‖ = |-(k : ℝ) + 2 * (m : ℝ)| := by
      rw [show (-(k : ℂ) + 2 * (m : ℂ)) = ((-(k : ℝ) + 2 * (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have habs : ‖-(k : ℂ) + 2 * (m : ℂ)‖ ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [hreal]
      have hle : |-(k : ℝ) + 2 * (m : ℝ)| ≤ (k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (-(k : ℝ) + 2 * (m : ℝ))]
    rw [norm_mul, mul_pow]
    have hnn : 0 ≤ ‖w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ)‖ ^ 2 *
        ((m.factorial * (k - m).factorial : ℕ) : ℝ) := by positivity
    nlinarith
  have hkn : 0 ≤ (k : ℝ) * ‖toHilbert (coherentSector w z k)‖ := by positivity
  nlinarith [norm_nonneg (toHilbert (hoppingH (coherentSector w z k)))]

private lemma summable_hoppingH_coherentSector (w z : ℂ) :
    Summable (fun k : ℕ => toHilbert (hoppingH (coherentSector w z k))) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_mul_sqrt_pow_div_factorial (R := ‖w‖ ^ 2 + ‖z‖ ^ 2) (C := 2)
      (by positivity) (by norm_num))
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hnorm : ‖toHilbert (coherentSector w z k)‖ =
      Real.sqrt ((‖w‖ ^ 2 + ‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
    rw [← norm_sq_coherentSector w z k, Real.sqrt_sq (norm_nonneg _)]
  exact (norm_hoppingH_coherentSector_le w z k).trans
    (by rw [hnorm]; exact mul_le_mul_of_nonneg_right hk_le (Real.sqrt_nonneg _))

/-- The Hilbert-space vector $\mathcal{H}|w, z\rangle \in \mathrm{FockHilbert}$. -/
noncomputable def hoppingHCoherentState (w z : ℂ) : FockHilbert :=
  coherentPrefactor w z • ∑' k : ℕ, toHilbert (hoppingH (coherentSector w z k))

lemma hoppingHCoherentState_def (w z : ℂ) :
    hoppingHCoherentState w z =
      coherentPrefactor w z • ∑' k : ℕ, toHilbert (hoppingH (coherentSector w z k)) := by rfl

/-- Explicit eigenbasis series expansion of $\mathcal{H}|w, z\rangle$ in `FockHilbert`. -/
theorem hasSum_hoppingHCoherentState (w z : ℂ) :
    HasSum (fun k : ℕ =>
      coherentPrefactor w z •
        toHilbert (∑ m ∈ Finset.range (k + 1),
          (w ^ m * z ^ (k - m) / ((m.factorial * (k - m).factorial : ℕ) : ℂ) *
            (-(k : ℂ) + 2 * (m : ℂ))) • eigenvec k m))
      (hoppingHCoherentState w z) := by
  rw [hoppingHCoherentState_def]
  exact ((summable_hoppingH_coherentSector w z).hasSum.const_smul (coherentPrefactor w z)).congr_fun
    fun k => by rw [hoppingH_coherentSector]

/-- Coordinate verification that `hoppingHCoherentState w z` equals the action of `hoppingHCoord`
on `coherentState w z`. -/
theorem hoppingHCoord_coherentState (w z : ℂ) (n : ℕ+) :
    hoppingHCoord (coherentState w z : ℕ+ → ℂ) n = (hoppingHCoherentState w z : ℕ+ → ℂ) n := by
  have hsum := hasSum_coherentState w z
  have hH : HasSum (fun k => hoppingHCoord ((coherentPrefactor w z •
      toHilbert (coherentSector w z k) : FockHilbert) : ℕ+ → ℂ) n)
      (hoppingHCoord (coherentState w z : ℕ+ → ℂ) n) := by
    simp only [hoppingHCoord_def]
    exact (hasSum_createCoord_of_hasSum (fun m => hasSum_annihilCoord hsum 3 m) 2 n).add
      (hasSum_createCoord_of_hasSum (fun m => hasSum_annihilCoord hsum 2 m) 3 n)
  have hterm : ∀ k : ℕ,
      hoppingHCoord ((coherentPrefactor w z •
          toHilbert (coherentSector w z k) : FockHilbert) : ℕ+ → ℂ) n =
        ((coherentPrefactor w z •
          toHilbert (hoppingH (coherentSector w z k)) : FockHilbert) : ℕ+ → ℂ) n := fun k => by
    rw [← map_smul, hoppingHCoord_toHilbert, map_smul, map_smul]
  simp_rw [hterm] at hH
  have hrhs := hasSum_coord_eval
    ((summable_hoppingH_coherentSector w z).hasSum.const_smul (coherentPrefactor w z)) n
  rw [← hoppingHCoherentState_def] at hrhs
  exact hH.unique hrhs

/-- Energy expectation value $\langle w, z | \mathcal{H} | w, z \rangle = |w|^2 - |z|^2$. -/
theorem inner_coherentState_hoppingH (w z : ℂ) :
    ⟪coherentState w z, hoppingHCoherentState w z⟫_ℂ = ((‖w‖ ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [coherentState_def, hoppingHCoherentState_def, inner_smul_left, inner_smul_right,
    inner_tsum_left (summable_coherentSector w z)]
  have hdiag : ∀ k : ℕ,
      ⟪toHilbert (coherentSector w z k),
        ∑' k', toHilbert (hoppingH (coherentSector w z k'))⟫_ℂ =
        ⟪toHilbert (coherentSector w z k), toHilbert (hoppingH (coherentSector w z k))⟫_ℂ :=
    fun k => by
      rw [inner_tsum_right _ (summable_hoppingH_coherentSector w z), tsum_eq_single k]
      intro k' hk'
      exact inner_eq_zero_of_mem_dimerSubspace hk'.symm (coherentSector_mem_dimerSubspace w z k)
        (hoppingH_mapsTo_dimerSubspace k' (coherentSector_mem_dimerSubspace w z k'))
  simp_rw [hdiag]
  have h0 : ⟪toHilbert (coherentSector w z 0), toHilbert (hoppingH (coherentSector w z 0))⟫_ℂ =
      0 := by
    rw [hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, cOp_coherentSector_zero, dOp_coherentSector_zero]; simp
  have hsucc : ∀ k : ℕ,
      ⟪toHilbert (coherentSector w z (k + 1)),
        toHilbert (hoppingH (coherentSector w z (k + 1)))⟫_ℂ =
        ((‖w‖ ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) *
          ⟪toHilbert (coherentSector w z k), toHilbert (coherentSector w z k)⟫_ℂ := fun k => by
    rw [hoppingH_eq_cDagOp_cOp_sub_dDagOp_dOp, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, map_sub, inner_sub_right, ← inner_cOp_left, ← inner_dOp_left,
      cOp_coherentSector, dOp_coherentSector, map_smul, map_smul, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, ← mul_assoc, ← mul_assoc,
      Complex.conj_mul', Complex.conj_mul', ← sub_mul, ofReal_sub, ofReal_pow, ofReal_pow]
  have hsum_norm : Summable (fun k : ℕ =>
      ⟪toHilbert (coherentSector w z k), toHilbert (coherentSector w z k)⟫_ℂ) := by
    have heq : ∀ k : ℕ, ⟪toHilbert (coherentSector w z k), toHilbert (coherentSector w z k)⟫_ℂ =
        (((‖w‖ ^ 2 + ‖z‖ ^ 2) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := fun k => by
      rw [inner_self_eq_norm_sq_to_K, ← norm_sq_coherentSector w z k]; push_cast; rfl
    simp_rw [heq]
    exact Complex.ofRealCLM.summable (Real.summable_pow_div_factorial (‖w‖ ^ 2 + ‖z‖ ^ 2))
  have hsum_H : Summable (fun k : ℕ =>
      ⟪toHilbert (coherentSector w z k), toHilbert (hoppingH (coherentSector w z k))⟫_ℂ) := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hsucc]
    exact hsum_norm.mul_left _
  rw [hsum_H.tsum_eq_zero_add, h0, zero_add]
  simp_rw [hsucc]
  rw [tsum_mul_left]
  have hone : starRingEnd ℂ (coherentPrefactor w z) *
      (coherentPrefactor w z *
        ∑' k : ℕ, ⟪toHilbert (coherentSector w z k), toHilbert (coherentSector w z k)⟫_ℂ) = 1 := by
    have hself : ⟪coherentState w z, coherentState w z⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, norm_coherentState]; simp
    rw [← hself, coherentState_def, inner_smul_left, inner_smul_right,
      inner_tsum_left (summable_coherentSector w z)]
    congr 2
    refine tsum_congr fun k => ?_
    rw [inner_tsum_right _ (summable_coherentSector w z), tsum_eq_single k]
    intro k' hk'
    exact inner_eq_zero_of_mem_dimerSubspace hk'.symm
      (coherentSector_mem_dimerSubspace w z k) (coherentSector_mem_dimerSubspace w z k')
  linear_combination ((‖w‖ ^ 2 - ‖z‖ ^ 2 : ℝ) : ℂ) * hone

/-! ## Energy Measurement Probability Distribution and Source Erratum -/

/-- The energy measurement probability $\mathcal{P}(E = \alpha)$ for the coherent state
$|w, z\rangle$ at eigenvalue $\alpha \in \mathbb{Z}$. -/
noncomputable def energyProb (w z : ℂ) (α : ℤ) : ℝ :=
  ∑' n : ℕ,
    ‖⟪toHilbert (normalizedEigenvec (2 * n + α.natAbs)
      (if 0 ≤ α then n + α.natAbs else n)), coherentState w z⟫_ℂ‖ ^ 2

lemma energyProb_def (w z : ℂ) (α : ℤ) :
    energyProb w z α =
      ∑' n : ℕ,
        ‖⟪toHilbert (normalizedEigenvec (2 * n + α.natAbs)
          (if 0 ≤ α then n + α.natAbs else n)), coherentState w z⟫_ℂ‖ ^ 2 := by rfl

/-- `energyProb w z α` sums the squared Born amplitudes $|\langle e_{k, m} | w, z \rangle|^2$
over all eigenstate indices $(k, m)$ with $m \le k$ and eigenvalue $-k + 2m = \alpha$. -/
theorem energyProb_eq_tsum_pairs (w z : ℂ) (α : ℤ) :
    energyProb w z α =
      ∑' p : {p : ℕ × ℕ // p.2 ≤ p.1 ∧ -(p.1 : ℤ) + 2 * (p.2 : ℤ) = α},
        ‖⟪toHilbert (normalizedEigenvec p.1.1 p.1.2), coherentState w z⟫_ℂ‖ ^ 2 := by
  let e : ℕ ≃ {p : ℕ × ℕ // p.2 ≤ p.1 ∧ -(p.1 : ℤ) + 2 * (p.2 : ℤ) = α} :=
    { toFun := fun n =>
        ⟨(2 * n + α.natAbs, if 0 ≤ α then n + α.natAbs else n), by
          split_ifs with hα <;> exact ⟨by omega, by omega⟩⟩
      invFun := fun p => if 0 ≤ α then p.1.1 - p.1.2 else p.1.2
      left_inv := fun n => by dsimp only; split_ifs with hα <;> omega
      right_inv := fun ⟨⟨k, m⟩, hm, hα⟩ => by
        apply Subtype.ext; dsimp only
        split_ifs with h0 <;> exact Prod.ext (by omega) (by omega) }
  rw [energyProb_def, ← e.tsum_eq]
  rfl

private lemma norm_sq_inner_normalizedEigenvec_coherentState (w z : ℂ) (k m : ℕ) (hm : m ≤ k) :
    ‖⟪toHilbert (normalizedEigenvec k m), coherentState w z⟫_ℂ‖ ^ 2 =
      Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) *
        ((‖w‖ ^ 2) ^ m / (m.factorial : ℝ)) *
        ((‖z‖ ^ 2) ^ (k - m) / ((k - m).factorial : ℝ)) := by
  rw [inner_normalizedEigenvec_coherentState w z k m hm, coherentPrefactor_def, norm_mul,
    norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * (-(‖w‖ ^ 2 + ‖z‖ ^ 2) / 2) = -(‖w‖ ^ 2 + ‖z‖ ^ 2) := by push_cast; ring
  rw [hexp, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm (k - m) 2, pow_mul, pow_mul]
  ring

/-- Energy measurement probability $\mathcal{P}(E = \alpha)$ for $\alpha \ge 0$. -/
theorem energyProb_nonneg (w z : ℂ) (α : ℕ) :
    energyProb w z (α : ℤ) =
      Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) * (‖w‖ ^ (2 * α)) *
        ∑' n : ℕ, (‖w * z‖ ^ (2 * n)) / ((n.factorial * (n + α).factorial : ℕ) : ℝ) := by
  rw [energyProb_def, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have h0 : (0 : ℤ) ≤ (α : ℤ) := Int.natCast_nonneg α
  simp only [h0, ↓reduceIte, Int.natAbs_natCast]
  rw [norm_sq_inner_normalizedEigenvec_coherentState w z (2 * n + α) (n + α) (by omega),
    show 2 * n + α - (n + α) = n by omega, norm_mul, mul_pow, pow_add, ← pow_mul, ← pow_mul,
    ← pow_mul]
  push_cast; ring

/-- Corrected energy measurement probability $\mathcal{P}(E = \alpha)$ for $\alpha < 0$
(replacing the printed $|z|^{2\alpha}$ by $|z|^{-2\alpha} = |z|^{2|\alpha|}$). -/
theorem energyProb_neg_corrected (w z : ℂ) (α : ℤ) (hα : α < 0) :
    energyProb w z α =
      Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) * (‖z‖ ^ (2 * (-α).toNat)) *
        ∑' n : ℕ, (‖w * z‖ ^ (2 * n)) / ((n.factorial * (n + (-α).toNat).factorial : ℕ) : ℝ) := by
  rw [energyProb_def, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hnot : ¬ (0 : ℤ) ≤ α := not_le.mpr hα
  have hnat : α.natAbs = (-α).toNat := by omega
  simp only [hnot, ↓reduceIte, hnat]
  rw [norm_sq_inner_normalizedEigenvec_coherentState w z (2 * n + (-α).toNat) n (by omega),
    show 2 * n + (-α).toNat - n = n + (-α).toNat by omega, norm_mul, mul_pow, pow_add,
    ← pow_mul, ← pow_mul, ← pow_mul]
  push_cast; ring

/-- The energy measurement probabilities $\mathcal{P}(E = \alpha)$ sum to $1$ over
$\alpha \in \mathbb{Z}$. -/
theorem tsum_energyProb (w z : ℂ) : ∑' α : ℤ, energyProb w z α = 1 := by
  let f : ℕ × ℕ → ℝ := fun p =>
    Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) *
      ((‖w‖ ^ 2) ^ p.1 / (p.1.factorial : ℝ)) *
      ((‖z‖ ^ 2) ^ p.2 / (p.2.factorial : ℝ))
  have hsw : Summable (fun m : ℕ => (‖w‖ ^ 2) ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (‖w‖ ^ 2)
  have hsz : Summable (fun r : ℕ => (‖z‖ ^ 2) ^ r / (r.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (‖z‖ ^ 2)
  have hprod : Summable (fun p : ℕ × ℕ =>
      ((‖w‖ ^ 2) ^ p.1 / (p.1.factorial : ℝ)) * ((‖z‖ ^ 2) ^ p.2 / (p.2.factorial : ℝ))) :=
    hsw.mul_of_nonneg hsz (fun _ => by positivity) (fun _ => by positivity)
  have hf : Summable f := by
    simpa only [f, mul_assoc] using hprod.mul_left (Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)))
  have hfib : ∑' α : ℤ, ∑' p : (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {α}, f p =
      ∑' p : ℕ × ℕ, f p :=
    (hf.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))).tsum_eq
  have hmatch : ∀ α : ℤ,
      energyProb w z α =
        ∑' p : (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {α}, f p := fun α => by
    let e : ℕ ≃ (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ)) ⁻¹' {α} :=
      { toFun := fun n =>
          ⟨(if 0 ≤ α then n + α.natAbs else n, if 0 ≤ α then n else n + α.natAbs), by
            change ((if 0 ≤ α then n + α.natAbs else n : ℕ) : ℤ) -
              ((if 0 ≤ α then n else n + α.natAbs : ℕ) : ℤ) = α
            split_ifs with hα <;> omega⟩
        invFun := fun p => if 0 ≤ α then p.1.2 else p.1.1
        left_inv := fun n => by dsimp only; split_ifs with hα <;> omega
        right_inv := fun ⟨⟨m, r⟩, h⟩ => by
          change (m : ℤ) - (r : ℤ) = α at h
          apply Subtype.ext; dsimp only
          split_ifs with h0
          · exact Prod.ext (by omega) rfl
          · exact Prod.ext rfl (by omega) }
    rw [energyProb_def, ← e.tsum_eq]
    refine tsum_congr fun n => ?_
    have hm_le : (if 0 ≤ α then n + α.natAbs else n) ≤ 2 * n + α.natAbs := by split_ifs <;> omega
    rw [norm_sq_inner_normalizedEigenvec_coherentState w z _ _ hm_le]
    dsimp only [e, Equiv.coe_fn_mk, f]
    rw [show 2 * n + α.natAbs - (if 0 ≤ α then n + α.natAbs else n) =
      if 0 ≤ α then n else n + α.natAbs by split_ifs <;> omega]
  simp_rw [hmatch]
  rw [hfib]
  have htotal : ∑' p : ℕ × ℕ, f p =
      Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) *
        ((∑' m : ℕ, (‖w‖ ^ 2) ^ m / (m.factorial : ℝ)) *
          (∑' r : ℕ, (‖z‖ ^ 2) ^ r / (r.factorial : ℝ))) := by
    simp only [f, mul_assoc]
    rw [tsum_mul_left, tsum_mul_tsum_of_summable_norm hsw.norm hsz.norm]
  rw [htotal]
  have hw_exp : ∑' m : ℕ, (‖w‖ ^ 2) ^ m / (m.factorial : ℝ) = Real.exp (‖w‖ ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hz_exp : ∑' r : ℕ, (‖z‖ ^ 2) ^ r / (r.factorial : ℝ) = Real.exp (‖z‖ ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hw_exp, hz_exp, ← Real.exp_add, ← Real.exp_add,
    show -(‖w‖ ^ 2 + ‖z‖ ^ 2) + (‖w‖ ^ 2 + ‖z‖ ^ 2) = 0 by ring, Real.exp_zero]

/-- Counterexample refuting the literal printed negative-energy formula (with $|z|^{2\alpha}$
instead of $|z|^{-2\alpha}$): at $(w, z, \alpha) = (0, 2, -1)$, the true probability is
$4 e^{-4}$ whereas the literal formula gives $\frac{1}{4} e^{-4}$. -/
theorem erratum_energyProb_neg_counterexample :
    let w : ℂ := 0
    let z : ℂ := 2
    let α : ℤ := -1
    energyProb w z α ≠
      Real.exp (-(‖w‖ ^ 2 + ‖z‖ ^ 2)) * (‖z‖ ^ (2 * α)) *
        ∑' n : ℕ, (‖w * z‖ ^ (2 * n)) / ((n.factorial * (n + (-α).toNat).factorial : ℕ) : ℝ) := by
  dsimp only
  rw [energyProb_neg_corrected 0 2 (-1) (by decide)]
  have htsum : (∑' n : ℕ, (‖(0 : ℂ) * 2‖ ^ (2 * n)) /
      ((n.factorial * (n + (-(-1 : ℤ)).toNat).factorial : ℕ) : ℝ)) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow (by omega : 2 * n ≠ 0)]
  rw [htsum, mul_one, mul_one]
  have hz : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hw : ‖(0 : ℂ)‖ = 0 := norm_zero
  rw [hz, hw]
  have hsimp : -(0 ^ 2 + 2 ^ 2 : ℝ) = -4 := by norm_num
  rw [hsimp]
  have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have hlhs : Real.exp (-4) * (2 : ℝ) ^ (2 * (-(-1 : ℤ)).toNat) = 4 * Real.exp (-4) := by
    norm_num; ring
  have hrhs : Real.exp (-4) * (2 : ℝ) ^ (2 * (-1 : ℤ)) = (1 / 4 : ℝ) * Real.exp (-4) := by
    norm_num; ring
  rw [hlhs, hrhs]
  linarith

end Papers.arxiv_2605_04598
