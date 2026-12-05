module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15462.CuspForms
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.HeckeModular
public import Papers.arxiv_2606_15462.HeckeOperators

import Papers.arxiv_2606_15462.CuspLaurent
import Papers.arxiv_2606_15462.EisensteinLagrange
import Papers.arxiv_2606_15462.FrickeIdentities
import Papers.arxiv_2606_15462.HypergeomGrowth
import Papers.arxiv_2606_15462.PoleLowering

/-!
# Sparse Cartier Defect and the Full `p^{4r}` Supercongruence Tower

This module formalizes Sections 6 and 7 (`sec:sparse`, `sec:proof`) and Theorem 1.1
(`thm:main-intro`) of `arXiv:2606.15462`:

1. Definition of the sparse Cartier defect `ℱ_{m,s}` and its modular Hecke lift `𝒢_{m,s}`.
2. Pole order bound `ℱ_{m,s} = O(q^{-m+1})` (`sparseDefect_pole_order`, `lem:sparse-pole`).
3. Inductive comparison `𝒢_{m,s} ≡ ℱ_{m,s} (mod p^{4(s+1)})` (`heckeLiftQ_congr_sparseDefect`,
   `lem:G-F-comparison`).
4. Modularity and cusp `0` holomorphy of `𝒢_{m,s}` (`heckeLiftMF_isHolomorphicAtZero`,
   `lem:G-cusps`).
5. Proof of the sparse Cartier tower `ℱ_{m,s} ≡ 0 (mod p^{4(s+1)})` by induction on `s` via
   `ℤ_{(p)}`-pole lowering and Fricke order vanishing at cusp `0` (`sparseDefect_congr_zero`,
   `thm:sparse-tower`).
6. Deduction of the full prime-power supercongruence tower
   `A_{m p^r} ≡ A_{m p^{r-1}} (mod p^{4r})` (`hypergeomCubeCoeff_congr_tower`,
   `hypergeomCubeCoeff_zmodEq_tower`, `thm:main`, `thm:main-intro`), together with a concrete
   verification at `p = 5, m = 1, r = 1`.

## Main definitions

* `Papers.«arxiv-2606.15462».sparseDefect`: the sparse Cartier defect
  `ℱ_{m,s} = Λ_p^s (Λ_p (C / t^{m p^{s+1}}) - C / t^{m p^s})`.
* `Papers.«arxiv-2606.15462».heckeLiftQ`: formal Laurent series of the modular Hecke lift `𝒢_{m,s}`.
* `Papers.«arxiv-2606.15462».heckeLiftMF`: the modular Hecke lift
  `𝒢_{m,s} = T_{p^{s+1}}(C / t^{m p^{s+1}}) - T_{p^s}(C / t^{m p^s})` in `M₅^!(Γ₀(3), χ₃)`.

## Main results

* `Papers.«arxiv-2606.15462».sparseDefect_pole_order`: `ℱ_{m,s} = O(q^{-m+1})` (`lem:sparse-pole`).
* `Papers.«arxiv-2606.15462».heckeLiftQ_congr_sparseDefect`:
  `𝒢_{m,s} ≡ ℱ_{m,s} (mod p^{4(s+1)})` (`lem:G-F-comparison`).
* `Papers.«arxiv-2606.15462».heckeLiftMF_isHolomorphicAtZero`: `𝒢_{m,s}` has poles only at `∞`
  (`lem:G-cusps`).
* `Papers.«arxiv-2606.15462».sparseDefect_congr_zero`:
  `ℱ_{m,s} ≡ 0 (mod p^{4(s+1)})` (`thm:sparse-tower`).
* `Papers.«arxiv-2606.15462».hypergeomCubeCoeff_zmodEq_tower`:
  `A_{m p^r} ≡ A_{m p^{r-1}} (mod p^{4r})` (`thm:main`, `thm:main-intro`).

## Source correspondence

* Section 1 (`thm:main-intro`), Section 6 (`lem:sparse-pole`, `lem:G-F-comparison`, `lem:G-cusps`),
  and Section 7 (`thm:sparse-tower`, `thm:main`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Sparse Cartier Defect and Modular Hecke Lift (Section 6) -/

/-- The sparse Cartier defect `ℱ_{m,s} = Λ_p^s (Λ_p (C / t^{m p^{s+1}}) - C / t^{m p^s})` in
`ℚ⸨X⸩`. -/
noncomputable def sparseDefect (p : ℕ) (hp : 0 < p) (m s : ℕ) : ℚ⸨X⸩ :=
  (cartierOp p hp)^[s]
    (cartierOp p hp (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))) -
      cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s))

/-- Unfolded definition of `sparseDefect`. -/
theorem sparseDefect_def (p : ℕ) (hp : 0 < p) (m s : ℕ) :
    sparseDefect p hp m s =
      (cartierOp p hp)^[s]
        (cartierOp p hp (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))) -
          cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s)) := by
  rw [sparseDefect]

private theorem iterate_cartierOp_sub {R : Type*} [AddCommGroup R] (p : ℕ) (hp : 0 < p)
    (s : ℕ) (f g : R⸨X⸩) :
    (cartierOp p hp)^[s] (f - g) = (cartierOp p hp)^[s] f - (cartierOp p hp)^[s] g := by
  induction s generalizing f g with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, cartierOp_sub]

private theorem iterate_verschiebungOp_sub {R : Type*} [AddCommGroup R] (p : ℕ) (hp : 0 < p)
    (s : ℕ) (f g : R⸨X⸩) :
    (verschiebungOp p hp)^[s] (f - g) =
      (verschiebungOp p hp)^[s] f - (verschiebungOp p hp)^[s] g := by
  induction s generalizing f g with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, verschiebungOp_sub]

/-- Equivalent form `ℱ_{m,s} = Λ_p^{s+1}(C / t^{m p^{s+1}}) - Λ_p^s(C / t^{m p^s})`. -/
theorem sparseDefect_eq_sub (p : ℕ) (hp : 0 < p) (m s : ℕ) :
    sparseDefect p hp m s =
      (cartierOp p hp)^[s + 1] (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))) -
        (cartierOp p hp)^[s] (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s)) := by
  rw [sparseDefect_def, iterate_cartierOp_sub, Function.iterate_succ_apply]

/-- Formal Laurent series of the modular Hecke lift
`𝒢_{m,s} = T_{p^{s+1}}(C / t^{m p^{s+1}}) - T_{p^s}(C / t^{m p^s})` in `ℚ⸨X⸩`. -/
noncomputable def heckeLiftQ (p : ℕ) (hp : 0 < p) (m s : ℕ) : ℚ⸨X⸩ :=
  heckePrimePowerLaurent p hp (s + 1) (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))) -
    heckePrimePowerLaurent p hp s (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s))

/-- Unfolded definition of `heckeLiftQ`. -/
theorem heckeLiftQ_def (p : ℕ) (hp : 0 < p) (m s : ℕ) :
    heckeLiftQ p hp m s =
      heckePrimePowerLaurent p hp (s + 1) (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))) -
        heckePrimePowerLaurent p hp s (cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s)) := by
  rw [heckeLiftQ]

/-- The modular Hecke lift `𝒢_{m,s} = T_{p^{s+1}}(C / t^{m p^{s+1}}) - T_{p^s}(C / t^{m p^s})`
in `M₅^!(Γ₀(3), χ₃)`. -/
noncomputable def heckeLiftMF {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (m s : ℕ) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 :=
  subMF (heckePrimePowerMF hp hp3 (s + 1) (formCDivTPowMF (m * p ^ (s + 1))))
    (heckePrimePowerMF hp hp3 s (formCDivTPowMF (m * p ^ s)))

/-- Unfolded definition of `heckeLiftMF`. -/
theorem heckeLiftMF_def {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (m s : ℕ) :
    heckeLiftMF hp hp3 m s =
      subMF (heckePrimePowerMF hp hp3 (s + 1) (formCDivTPowMF (m * p ^ (s + 1))))
        (heckePrimePowerMF hp hp3 s (formCDivTPowMF (m * p ^ s))) := by
  rw [heckeLiftMF]

/-- **Lemma `lem:sparse-pole`**: for every `p > 0` and `m, s ≥ 0`,
`ℱ_{m,s} = O(q^{-m+1})` at `∞` (all coefficients of degree `< -m + 1` vanish). -/
theorem sparseDefect_pole_order (p : ℕ) (hp : 0 < p) (m s : ℕ) :
    ∀ n : ℤ, n < -(m : ℤ) + 1 → (sparseDefect p hp m s).coeff n = 0 := by
  intro n hn
  rw [sparseDefect_def, coeff_iterate_cartierOp, HahnSeries.coeff_sub, coeff_cartierOp]
  have hle : n ≤ -(m : ℤ) := by omega
  have hps_pos : (0 : ℤ) < (p : ℤ) ^ s := pow_pos (Int.natCast_pos.mpr hp) s
  have hle_ps : n * (p : ℤ) ^ s ≤ -((m * p ^ s : ℕ) : ℤ) := by
    push_cast
    calc n * (p : ℤ) ^ s ≤ -(m : ℤ) * (p : ℤ) ^ s :=
          Int.mul_le_mul_of_nonneg_right hle hps_pos.le
      _ = -((m : ℤ) * (p : ℤ) ^ s) := by ring
  rcases lt_or_eq_of_le hle_ps with hlt | heq
  · have hlt1 : n * (p : ℤ) ^ s * (p : ℤ) < -((m * p ^ (s + 1) : ℕ) : ℤ) := by
      push_cast
      have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
      calc n * (p : ℤ) ^ s * (p : ℤ)
          < -((m : ℤ) * (p : ℤ) ^ s) * (p : ℤ) :=
            Int.mul_lt_mul_of_pos_right (by push_cast at hlt; exact hlt) hpZ
        _ = -((m : ℤ) * ((p : ℤ) ^ s * (p : ℤ))) := by ring
        _ = -((m : ℤ) * (p : ℤ) ^ (s + 1)) := by rw [← pow_succ]
    rw [coeff_cLaurent_div_tLaurent_pow_of_lt ℚ _ hlt1,
      coeff_cLaurent_div_tLaurent_pow_of_lt ℚ _ hlt, sub_self]
  · have heq1 : n * (p : ℤ) ^ s * (p : ℤ) = -((m * p ^ (s + 1) : ℕ) : ℤ) := by
      rw [heq]; push_cast; rw [pow_succ]; ring
    rw [heq1, heq, coeff_cLaurent_div_tLaurent_pow_leading ℚ _,
      coeff_cLaurent_div_tLaurent_pow_leading ℚ _, sub_self]

private theorem isPAdicLaurent_cDivTPow {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    IsPAdicLaurent p (cLaurent ℚ / tLaurent ℚ ^ j) :=
  (isPAdicLaurent_def p _).mpr fun n ↦ by
    obtain ⟨m, hm⟩ := coeff_cLaurent_div_tLaurent_pow_isInt j n
    rw [hm]
    exact isPAdicRat_intCast hp m

private theorem isPAdicLaurent_heckeLiftQ {p : ℕ} (hp : Nat.Prime p) (m s : ℕ) :
    IsPAdicLaurent p (heckeLiftQ p hp.pos m s) :=
  isPAdicLaurent_sub hp
    (isPAdicLaurent_heckePrimePowerLaurent hp (s + 1) (isPAdicLaurent_cDivTPow hp _))
    (isPAdicLaurent_heckePrimePowerLaurent hp s (isPAdicLaurent_cDivTPow hp _))

/-- **Lemma `lem:G-F-comparison`**: if `ℱ_{M,t} ≡ 0 (mod p^{4(t+1)})` for all `t < s` and
`M ≥ 1`, then `𝒢_{m,s} ≡ ℱ_{m,s} (mod p^{4(s+1)})` for every `m ≥ 1`. -/
theorem heckeLiftQ_congr_sparseDefect {p : ℕ} (hp : Nat.Prime p) (m s : ℕ) (hm : 1 ≤ m)
    (ih : ∀ t : ℕ, t < s → ∀ M : ℕ, 1 ≤ M →
      LaurentCongrMod p (4 * (t + 1)) (sparseDefect p hp.pos M t) 0) :
    LaurentCongrMod p (4 * (s + 1)) (heckeLiftQ p hp.pos m s) (sparseDefect p hp.pos m s) := by
  have hp0 : 0 < p := hp.pos
  set fA : ℚ⸨X⸩ := cLaurent ℚ / tLaurent ℚ ^ (m * p ^ (s + 1))
  set fB : ℚ⸨X⸩ := cLaurent ℚ / tLaurent ℚ ^ (m * p ^ s)
  have hG1 :
      heckePrimePowerLaurent p hp0 (s + 1) fA =
        (cartierOp p hp0)^[s + 1] fA +
          (∑ i ∈ Finset.Ico 1 (s + 1),
            ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
              ((verschiebungOp p hp0)^[i] ((cartierOp p hp0)^[s + 1 - i] fA))) +
          ((chi3Int p : ℚ) ^ (s + 1) * (p : ℚ) ^ (4 * (s + 1))) •
            ((verschiebungOp p hp0)^[s + 1] fA) := by
    rw [heckePrimePowerLaurent_def, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < s + 1)]
    simp only [Nat.sub_zero, pow_zero, mul_zero, one_mul, Function.iterate_zero, id_eq, one_smul,
      Nat.sub_self]
  have hG0 :
      heckePrimePowerLaurent p hp0 s fB =
        (cartierOp p hp0)^[s] fB +
          ∑ i ∈ Finset.Ico 1 (s + 1),
            ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
              ((verschiebungOp p hp0)^[i] ((cartierOp p hp0)^[s - i] fB)) := by
    rw [heckePrimePowerLaurent_def, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < s + 1)]
    simp
  have hdiff :
      heckeLiftQ p hp0 m s - sparseDefect p hp0 m s =
        (∑ i ∈ Finset.Ico 1 (s + 1),
          ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
            ((verschiebungOp p hp0)^[i] (sparseDefect p hp0 (m * p ^ i) (s - i)))) +
          ((chi3Int p : ℚ) ^ (s + 1) * (p : ℚ) ^ (4 * (s + 1))) •
            ((verschiebungOp p hp0)^[s + 1] fA) := by
    rw [heckeLiftQ_def, sparseDefect_eq_sub]
    change heckePrimePowerLaurent p hp0 (s + 1) fA - heckePrimePowerLaurent p hp0 s fB -
        ((cartierOp p hp0)^[s + 1] fA - (cartierOp p hp0)^[s] fB) = _
    rw [hG1, hG0]
    have hsum_sub :
        (∑ i ∈ Finset.Ico 1 (s + 1),
          ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
            ((verschiebungOp p hp0)^[i] ((cartierOp p hp0)^[s + 1 - i] fA))) -
        (∑ i ∈ Finset.Ico 1 (s + 1),
          ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
            ((verschiebungOp p hp0)^[i] ((cartierOp p hp0)^[s - i] fB))) =
        ∑ i ∈ Finset.Ico 1 (s + 1),
          ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
            ((verschiebungOp p hp0)^[i] (sparseDefect p hp0 (m * p ^ i) (s - i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hsub_eq :
          (cartierOp p hp0)^[s + 1 - i] fA - (cartierOp p hp0)^[s - i] fB =
            sparseDefect p hp0 (m * p ^ i) (s - i) := by
        have hs1 : s + 1 - i = (s - i) + 1 := by omega
        have he1 : m * p ^ (s + 1) = (m * p ^ i) * p ^ (s - i + 1) := by
          rw [mul_assoc, ← pow_add, show i + (s - i + 1) = s + 1 by omega]
        have he0 : m * p ^ s = (m * p ^ i) * p ^ (s - i) := by
          rw [mul_assoc, ← pow_add, show i + (s - i) = s by omega]
        rw [sparseDefect_eq_sub, hs1]
        simp only [fA, fB, he1, he0]
      rw [← hsub_eq, ← smul_sub, ← iterate_verschiebungOp_sub]
    rw [← hsum_sub]
    abel
  have hzero :
      LaurentCongrMod p (4 * (s + 1)) (heckeLiftQ p hp0 m s - sparseDefect p hp0 m s) 0 := by
    rw [hdiff]
    have hsum0 : LaurentCongrMod p (4 * (s + 1))
        (∑ i ∈ Finset.Ico 1 (s + 1),
          ((chi3Int p : ℚ) ^ i * (p : ℚ) ^ (4 * i)) •
            ((verschiebungOp p hp0)^[i] (sparseDefect p hp0 (m * p ^ i) (s - i)))) 0 := by
      refine laurentCongrMod_sum_zero hp _ _ fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have h_ih := ih (s - i) (by omega) (m * p ^ i) (Nat.mul_pos hm (pow_pos hp0 i))
      have hV := laurentCongrMod_iterate_verschiebungOp hp (hp0 := hp0) i h_ih
      have hV0 : (verschiebungOp p hp0)^[i] (0 : ℚ⸨X⸩) = 0 :=
        Function.iterate_fixed (by ext n; simp) i
      rw [hV0] at hV
      have hχ : IsPAdicRat p ((chi3Int p : ℚ) ^ i) := isPAdicRat_pow hp (isPAdicRat_intCast hp _) i
      have hS := laurentCongrMod_smul_pow_add hp (m := 4 * i) hχ hV
      rw [show 4 * i + 4 * (s - i + 1) = 4 * (s + 1) by omega] at hS
      exact hS
    have htail0 : LaurentCongrMod p (4 * (s + 1))
        (((chi3Int p : ℚ) ^ (s + 1) * (p : ℚ) ^ (4 * (s + 1))) •
          ((verschiebungOp p hp0)^[s + 1] fA)) 0 := by
      simpa only [← mul_assoc] using
        laurentCongrMod_verschiebungOp_pow hp (s + 1) (isPAdicLaurent_cDivTPow hp _)
    have hadd0 := laurentCongrMod_add hp hsum0 htail0
    rwa [add_zero] at hadd0
  have hadd := laurentCongrMod_add hp hzero (laurentCongrMod_refl hp (4 * (s + 1))
    (sparseDefect p hp0 m s))
  simpa using hadd

/-- **Lemma `lem:G-F-comparison` (`s = 0` case)**: without any induction hypothesis,
`𝒢_{m,0} ≡ ℱ_{m,0} (mod p^4)` for every `m ≥ 1`. -/
theorem heckeLiftQ_zero_congr_sparseDefect {p : ℕ} (hp : Nat.Prime p) (m : ℕ) (hm : 1 ≤ m) :
    LaurentCongrMod p 4 (heckeLiftQ p hp.pos m 0) (sparseDefect p hp.pos m 0) :=
  heckeLiftQ_congr_sparseDefect hp m 0 hm (fun _ ht ↦ absurd ht (Nat.not_lt_zero _))

/-- **Lemma `lem:G-cusps`**: for all `m ≥ 1` and `s ≥ 0`, `𝒢_{m,s} ∈ M₅^!(Γ₀(3), χ₃)` is
holomorphic at the cusp `0` (so its poles lie solely at `∞`). -/
theorem heckeLiftMF_isHolomorphicAtZero {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (m s : ℕ) :
    (heckeLiftMF hp hp3 m s).IsHolomorphicAtZero := by
  rw [heckeLiftMF_def]
  exact subMF_isHolomorphicAtZero
    (heckePrimePowerMF_isHolomorphicAtZero hp hp3 (s + 1) _ (formCDivTPowMF_isHolomorphicAtZero _))
    (heckePrimePowerMF_isHolomorphicAtZero hp hp3 s _ (formCDivTPowMF_isHolomorphicAtZero _))

/-! ### 2. Proof of the Sparse Cartier Tower (Section 7) -/

private theorem heckePrimePowerLaurent_map_coeff {p : ℕ} (hp : 0 < p) (a : ℕ)
    (gQ : ℚ⸨X⸩) (gC : ℂ⸨X⸩) (hg : ∀ n : ℤ, gC.coeff n = algebraMap ℚ ℂ (gQ.coeff n))
    (n : ℤ) :
    (heckePrimePowerLaurent p hp a gC).coeff n =
      algebraMap ℚ ℂ ((heckePrimePowerLaurent p hp a gQ).coeff n) := by
  have hcart : ∀ (k : ℕ) (m : ℤ),
      ((cartierOp p hp)^[k] gC).coeff m = algebraMap ℚ ℂ (((cartierOp p hp)^[k] gQ).coeff m) := by
    intro k m
    rw [coeff_iterate_cartierOp, coeff_iterate_cartierOp, hg]
  have hvers : ∀ (j k : ℕ) (m : ℤ),
      ((verschiebungOp p hp)^[j] ((cartierOp p hp)^[k] gC)).coeff m =
        algebraMap ℚ ℂ (((verschiebungOp p hp)^[j] ((cartierOp p hp)^[k] gQ)).coeff m) := by
    intro j k m
    rw [coeff_iterate_verschiebungOp, coeff_iterate_verschiebungOp]
    split_ifs with hdvd
    · exact hcart k _
    · rw [map_zero]
  rw [heckePrimePowerLaurent_def, heckePrimePowerLaurent_def, HahnSeries.coeff_sum,
    HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [HahnSeries.coeff_smul, smul_eq_mul, map_mul, map_pow, map_intCast, map_natCast]
  rw [hvers i (a - i) n]

private theorem heckeLiftMF_qExpansionInfty_map {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (m s : ℕ) (n : ℤ) :
    (heckeLiftMF hp hp3 m s).qExpansionInfty.coeff n =
      algebraMap ℚ ℂ ((heckeLiftQ p hp.pos m s).coeff n) := by
  rw [heckeLiftMF_def, subMF_qExpansionInfty, heckePrimePowerMF_qExpansionInfty,
    heckePrimePowerMF_qExpansionInfty, formCDivTPowMF_qExpansionInfty,
    formCDivTPowMF_qExpansionInfty, heckeLiftQ_def, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
    map_sub]
  rw [heckePrimePowerLaurent_map_coeff hp.pos (s + 1) _ _
    (coeff_cLaurent_div_tLaurent_pow_map (m * p ^ (s + 1))) n,
    heckePrimePowerLaurent_map_coeff hp.pos s _ _
    (coeff_cLaurent_div_tLaurent_pow_map (m * p ^ s)) n]

private theorem heckePrimePowerLaurent_pole_bound {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p)
    (a K : ℕ) {g : R⸨X⸩} (hg : ∀ n : ℤ, n < -(K : ℤ) → g.coeff n = 0)
    {n : ℤ} (hn : n < -((K * p ^ a : ℕ) : ℤ)) :
    (heckePrimePowerLaurent p hp a g).coeff n = 0 := by
  rw [heckePrimePowerLaurent_def, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp only [HahnSeries.coeff_smul, coeff_iterate_verschiebungOp, smul_eq_mul]
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    rw [Int.mul_ediv_cancel_left _ (pow_ne_zero i (Int.natCast_ne_zero.mpr hp.ne')),
      coeff_iterate_cartierOp]
    refine mul_eq_zero_of_right _ (hg _ ?_)
    have hpi_pos : (0 : ℤ) < (p : ℤ) ^ i := pow_pos (Int.natCast_pos.mpr hp) i
    have hpai_ge : (1 : ℤ) ≤ (p : ℤ) ^ (a - i) := by
      exact_mod_cast Nat.one_le_pow (a - i) p hp
    have hp_pow : (p : ℤ) ^ i * (p : ℤ) ^ (a - i) = (p : ℤ) ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hi)]
    have hn' : (p : ℤ) ^ i * r < -((K : ℤ) * (p : ℤ) ^ i * (p : ℤ) ^ (a - i)) := by
      push_cast at hn
      simpa [mul_assoc, hp_pow] using hn
    have hr_lt : r < -((K : ℤ) * (p : ℤ) ^ (a - i)) := by
      nlinarith
    have hr_neg : r < 0 := by
      have : (0 : ℤ) ≤ (K : ℤ) * (p : ℤ) ^ (a - i) := by positivity
      omega
    have h1 : r * (p : ℤ) ^ (a - i) ≤ r := by nlinarith
    have h2 : -((K : ℤ) * (p : ℤ) ^ (a - i)) ≤ -(K : ℤ) := by nlinarith
    omega
  · simp

private theorem heckeLiftMF_pole_bound {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (m s : ℕ)
    {n : ℤ} (hn : n < -((m * p ^ (2 * s + 2) : ℕ) : ℤ)) :
    (heckeLiftMF hp hp3 m s).qExpansionInfty.coeff n = 0 := by
  have hn1 : n < -(((m * p ^ (s + 1)) * p ^ (s + 1) : ℕ) : ℤ) := by
    rw [show (m * p ^ (s + 1)) * p ^ (s + 1) = m * p ^ (2 * s + 2) by
      rw [mul_assoc, ← pow_add]; congr 2; omega]
    exact hn
  have hn0 : n < -(((m * p ^ s) * p ^ s : ℕ) : ℤ) := by
    have hle : m * p ^ s * p ^ s ≤ m * p ^ (2 * s + 2) := by
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega))
    omega
  rw [heckeLiftMF_def, subMF_qExpansionInfty, heckePrimePowerMF_qExpansionInfty,
    heckePrimePowerMF_qExpansionInfty, formCDivTPowMF_qExpansionInfty,
    formCDivTPowMF_qExpansionInfty, HahnSeries.coeff_sub]
  rw [heckePrimePowerLaurent_pole_bound p hp.pos (s + 1) (m * p ^ (s + 1))
      (fun k hk ↦ coeff_cLaurent_div_tLaurent_pow_of_lt ℂ _ hk) hn1,
    heckePrimePowerLaurent_pole_bound p hp.pos s (m * p ^ s)
      (fun k hk ↦ coeff_cLaurent_div_tLaurent_pow_of_lt ℂ _ hk) hn0,
    sub_zero]

private theorem heckeLiftMF_qExpansionZero_order {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (m s : ℕ) {n : ℤ} (hn : n < (m : ℤ) + 1) :
    (heckeLiftMF hp hp3 m s).qExpansionZero.coeff n = 0 := by
  have hp_pos : 0 < p := hp.pos
  have hterm : ∀ (a : ℕ),
      (heckePrimePowerLaurent p hp_pos a ((formCDivTPowMF (m * p ^ a)).qExpansionZero)).coeff n =
        0 := by
    intro a
    have hle : n ≤ (m : ℤ) := by omega
    have hpa_pos : (0 : ℤ) < (p : ℤ) ^ a := pow_pos (Int.natCast_pos.mpr hp_pos) a
    have hmul : n * (p : ℤ) ^ a < ((m * p ^ a + 1 : ℕ) : ℤ) := by
      push_cast
      have h1 : n * (p : ℤ) ^ a ≤ (m : ℤ) * (p : ℤ) ^ a :=
        Int.mul_le_mul_of_nonneg_right hle hpa_pos.le
      omega
    exact heckePrimePowerLaurent_order_estimate hp.two_le a (m * p ^ a + 1)
      (fun k hk ↦ (ordZero_formCDivTPowMF (m * p ^ a)).1 k (by push_cast at hk; exact hk)) hmul
  rw [heckeLiftMF_def, subMF_qExpansionZero, heckePrimePowerMF_qExpansionZero,
    heckePrimePowerMF_qExpansionZero, HahnSeries.coeff_sub, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, hterm (s + 1), hterm s, mul_zero, mul_zero,
    sub_zero]

private theorem frickeW3_zero (k : ℤ) : frickeW3 k (0 : ℍ → ℂ) = 0 := by
  ext τ; simp [frickeW3_def, detSlash_def]

private theorem frickeW3_finset_sum {ι : Type*} (k : ℤ) (S : Finset ι) (c : ι → ℂ)
    (g : ι → ℍ → ℂ) :
    frickeW3 k (fun τ ↦ ∑ j ∈ S, c j * g j τ) = fun τ ↦ ∑ j ∈ S, c j * frickeW3 k (g j) τ := by
  classical
  induction S using Finset.induction_on with
  | empty => ext τ; simp [frickeW3_def, detSlash_def]
  | @insert j S hj ih =>
    have hfun : (fun τ ↦ ∑ x ∈ insert j S, c x * g x τ) =
        c j • g j + fun τ ↦ ∑ x ∈ S, c x * g x τ := by
      ext τ; rw [Finset.sum_insert hj]; rfl
    rw [hfun, frickeW3_add, frickeW3_smul, ih]
    ext τ
    rw [Finset.sum_insert hj]
    rfl

private theorem hasLaurentExpansion_frickeW3_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (g : ι → ℍ → ℂ) (L : ι → ℂ⸨X⸩)
    (hL : ∀ j ∈ S, HasLaurentExpansion (L j) (frickeW3 5 (g j))) :
    HasLaurentExpansion (∑ j ∈ S, c j • L j) (frickeW3 5 (fun τ ↦ ∑ j ∈ S, c j * g j τ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, frickeW3_finset_sum]
    exact (hasLaurentExpansion_def (0 : ℂ⸨X⸩) _).mpr ⟨0, fun _ _ ↦ by simp⟩
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj, frickeW3_finset_sum]
    have hfun : (fun τ ↦ ∑ x ∈ insert j S, c x * frickeW3 5 (g x) τ) =
        fun τ ↦ c j * frickeW3 5 (g j) τ + ∑ x ∈ S, c x * frickeW3 5 (g x) τ := by
      ext τ; rw [Finset.sum_insert hj]
    rw [hfun]
    refine hasLaurentExpansion_add
      (hasLaurentExpansion_smul (c j) (hL j (Finset.mem_insert_self j S))) ?_
    simpa [frickeW3_finset_sum] using ih (fun x hx ↦ hL x (Finset.mem_insert_of_mem hx))

private theorem coeff_tLaurent_mul_cLaurent_of_le_zero_tower {n : ℤ} (hn : n ≤ 0) :
    (tLaurent ℚ * cLaurent ℚ).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ≤ 0
  · rw [coeff_tLaurent_of_le_zero ℚ hx1, zero_mul]
  · rw [coeff_cLaurent_of_lt_zero ℚ (by omega), mul_zero]

/-- **Theorem `thm:sparse-tower`**: for every prime `p ≥ 5`, every `m ≥ 1`, and every `s ≥ 0`,
`ℱ_{m,s} ≡ 0 (mod p^{4(s+1)})` in `ℤ_{(p)}((q))`. -/
theorem sparseDefect_congr_zero {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m s : ℕ)
    (hm : 1 ≤ m) :
    LaurentCongrMod p (4 * (s + 1)) (sparseDefect p hp.pos m s) 0 := by
  have hp3 : p ≠ 3 := by omega
  induction s using Nat.strongRecOn generalizing m with
  | ind s ih =>
    have hcomp : LaurentCongrMod p (4 * (s + 1)) (heckeLiftQ p hp.pos m s)
        (sparseDefect p hp.pos m s) :=
      heckeLiftQ_congr_sparseDefect hp m s hm fun t ht M hM ↦ ih t ht M hM
    let N : ℕ := m * p ^ (2 * s + 2)
    have hf0 : (heckeLiftMF hp hp3 m s).IsHolomorphicAtZero :=
      heckeLiftMF_isHolomorphicAtZero hp hp3 m s
    have hpole : ∀ n : ℤ, n < -(N : ℤ) → (heckeLiftMF hp hp3 m s).qExpansionInfty.coeff n = 0 :=
      fun _ hn ↦ heckeLiftMF_pole_bound hp hp3 m s hn
    obtain ⟨β, α, hβp, hαp, hαz, hF_eq, hpt⟩ :=
      poleLoweringExpansion_pAdic (heckeLiftMF hp hp3 m s) hf0 N hpole hp
        (heckeLiftQ p hp.pos m s) (isPAdicLaurent_heckeLiftQ hp m s)
        (heckeLiftMF_qExpansionInfty_map hp hp3 m s)
    -- Step 1: Show `p^{4(s+1)} ∣_p (α j)` for all `j ≥ m` by descending induction from `N`.
    have hG_neg_congr : ∀ j : ℕ, m ≤ j →
        ∃ c : ℚ, IsPAdicRat p c ∧ (heckeLiftQ p hp.pos m s).coeff (-(j : ℤ)) =
          (p : ℚ) ^ (4 * (s + 1)) * c := by
      intro j hj
      have hsp0 : (sparseDefect p hp.pos m s).coeff (-(j : ℤ)) = 0 :=
        sparseDefect_pole_order p hp.pos m s (-(j : ℤ)) (by omega)
      obtain ⟨c, hc, hdiff⟩ := (laurentCongrMod_def _ _ _ _).mp hcomp (-(j : ℤ))
      rw [hsp0, sub_zero] at hdiff
      exact ⟨c, hc, hdiff⟩
    have hα_div_step : ∀ d j : ℕ, m ≤ j → j ≤ N → N - j ≤ d →
        ∃ c : ℚ, IsPAdicRat p c ∧ α j = (p : ℚ) ^ (4 * (s + 1)) * c := by
      intro d
      induction d with
      | zero =>
        intro j hj hmN hdj
        have hjN : j = N := by omega
        subst hjN
        obtain ⟨c, hc, hcG⟩ := hG_neg_congr N hj
        have hcoeffN : (heckeLiftQ p hp.pos m s).coeff (-(N : ℤ)) = α N := by
          rw [hF_eq, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul,
            coeff_tLaurent_mul_cLaurent_of_le_zero_tower (by omega), mul_zero, zero_add,
            HahnSeries.coeff_sum, Finset.sum_eq_single N]
          · rw [HahnSeries.coeff_smul, smul_eq_mul,
              coeff_cLaurent_div_tLaurent_pow_leading ℚ N, mul_one]
          · intro k hk hkN
            have hk_lt : k < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkN
            rw [HahnSeries.coeff_smul, smul_eq_mul,
              coeff_cLaurent_div_tLaurent_pow_of_lt ℚ k (n := -(N : ℤ)) (by omega), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hnot
        exact ⟨c, hc, hcoeffN ▸ hcG⟩
      | succ d ihd =>
        intro j hmj hjN hdj
        by_cases hle : N - j ≤ d
        · exact ihd j hmj hjN hle
        · obtain ⟨cG, hcG, hG_eq⟩ := hG_neg_congr j hmj
          have hcoeff_j : (heckeLiftQ p hp.pos m s).coeff (-(j : ℤ)) =
              α j + ∑ k ∈ (Finset.range (N + 1)).filter (j < ·),
                α k * (cLaurent ℚ / tLaurent ℚ ^ k).coeff (-(j : ℤ)) := by
            rw [hF_eq, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul,
              coeff_tLaurent_mul_cLaurent_of_le_zero_tower (by omega), mul_zero, zero_add,
              HahnSeries.coeff_sum]
            have hdecomp :
                (∑ k ∈ Finset.range (N + 1),
                    (α k • (cLaurent ℚ / tLaurent ℚ ^ k)).coeff (-(j : ℤ))) =
                  (∑ k ∈ (Finset.range (N + 1)).filter (fun k ↦ k ≤ j),
                    α k * (cLaurent ℚ / tLaurent ℚ ^ k).coeff (-(j : ℤ))) +
                  (∑ k ∈ (Finset.range (N + 1)).filter (j < ·),
                    α k * (cLaurent ℚ / tLaurent ℚ ^ k).coeff (-(j : ℤ))) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k ↦ k ≤ j)]
              refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul])
                (Finset.sum_congr (by ext k; simp [not_le]) fun k _ ↦ by simp [smul_eq_mul])
            rw [hdecomp]
            congr 1
            rw [Finset.sum_eq_single j]
            · rw [coeff_cLaurent_div_tLaurent_pow_leading ℚ j, mul_one]
            · intro k hk hkj
              rw [Finset.mem_filter] at hk
              have hk_lt : k < j := lt_of_le_of_ne hk.2 hkj
              rw [coeff_cLaurent_div_tLaurent_pow_of_lt ℚ k (n := -(j : ℤ)) (by omega), mul_zero]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjN), (le_rfl : j ≤ j)⟩ :
                  j ∈ (Finset.range (N + 1)).filter (fun k ↦ k ≤ j)) hnot
          have htail : ∃ cT : ℚ, IsPAdicRat p cT ∧
              (∑ k ∈ (Finset.range (N + 1)).filter (j < ·),
                α k * (cLaurent ℚ / tLaurent ℚ ^ k).coeff (-(j : ℤ))) =
              (p : ℚ) ^ (4 * (s + 1)) * cT := by
            have heach : ∀ k ∈ (Finset.range (N + 1)).filter (j < ·),
                ∃ c : ℚ, IsPAdicRat p c ∧
                  α k * (cLaurent ℚ / tLaurent ℚ ^ k).coeff (-(j : ℤ)) =
                  (p : ℚ) ^ (4 * (s + 1)) * c := by
              intro k hk
              rw [Finset.mem_filter, Finset.mem_range] at hk
              obtain ⟨ck, hck, hαk⟩ := ihd k (by omega) (by omega) (by omega)
              obtain ⟨z, hz⟩ := coeff_cLaurent_div_tLaurent_pow_isInt k (-(j : ℤ))
              refine ⟨ck * z, isPAdicRat_mul hp hck (isPAdicRat_intCast hp z), ?_⟩
              rw [hαk, hz]; ring
            choose c_fun hc_rat hc_eq using heach
            refine ⟨∑ k ∈ ((Finset.range (N + 1)).filter (j < ·)).attach,
                c_fun k.1 k.2, isPAdicRat_sum hp _ _ (fun k _ ↦ hc_rat k.1 k.2), ?_⟩
            rw [Finset.mul_sum, ← Finset.sum_attach]
            exact Finset.sum_congr rfl fun k _ ↦ hc_eq k.1 k.2
          obtain ⟨cT, hcT, htail_eq⟩ := htail
          refine ⟨cG - cT, isPAdicRat_sub hp hcG hcT, ?_⟩
          rw [mul_sub, ← hG_eq, ← htail_eq, hcoeff_j]
          ring
    have hα_ge_m : ∀ j : ℕ, m ≤ j →
        ∃ c : ℚ, IsPAdicRat p c ∧ α j = (p : ℚ) ^ (4 * (s + 1)) * c := by
      intro j hj
      by_cases hjN : j ≤ N
      · exact hα_div_step (N - j) j hj hjN le_rfl
      · exact ⟨0, isPAdicRat_zero hp, by rw [hαz j (not_le.mp hjN), mul_zero]⟩
    -- Step 2: Kill `β` and `α j` (`0 ≤ j < m`) via cusp `0` Fricke order vanishing.
    have hzero_eq :
        (heckeLiftMF hp hp3 m s).qExpansionZero =
          (β : ℂ) • tMulFormCMF.qExpansionZero +
            ∑ j ∈ Finset.range (N + 1), (α j : ℂ) • (formCDivTPowMF j).qExpansionZero := by
      have hL1 : HasLaurentExpansion (heckeLiftMF hp hp3 m s).qExpansionZero
          (frickeW3 5 (heckeLiftMF hp hp3 m s).toFun) :=
        (hasLaurentExpansion_def _ _).mpr (heckeLiftMF hp hp3 m s).hasSum_zero'
      have hL2 : HasLaurentExpansion
          ((β : ℂ) • tMulFormCMF.qExpansionZero +
            ∑ j ∈ Finset.range (N + 1), (α j : ℂ) • (formCDivTPowMF j).qExpansionZero)
          (frickeW3 5 (fun τ ↦ (β : ℂ) * tMulFormCMF τ +
            ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * formCDivTPowMF j τ)) := by
        have hfun : (fun τ ↦ (β : ℂ) * tMulFormCMF τ +
              ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * formCDivTPowMF j τ) =
            (β : ℂ) • tMulFormCMF.toFun +
              fun τ ↦ ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * formCDivTPowMF j τ := rfl
        rw [hfun, frickeW3_add, frickeW3_smul]
        refine hasLaurentExpansion_add
          (hasLaurentExpansion_smul (β : ℂ)
            ((hasLaurentExpansion_def _ _).mpr tMulFormCMF.hasSum_zero'))
          (hasLaurentExpansion_frickeW3_sum (Finset.range (N + 1)) (fun j ↦ (α j : ℂ))
            (fun j ↦ (formCDivTPowMF j).toFun) (fun j ↦ (formCDivTPowMF j).qExpansionZero)
            (fun j _ ↦ (hasLaurentExpansion_def _ _).mpr (formCDivTPowMF j).hasSum_zero'))
      have hfun_eq : (heckeLiftMF hp hp3 m s).toFun =
          fun τ ↦ (β : ℂ) * tMulFormCMF τ +
            ∑ j ∈ Finset.range (N + 1), (α j : ℂ) * formCDivTPowMF j τ := funext hpt
      rw [← hfun_eq] at hL2
      exact hasLaurentExpansion_unique hL1 hL2
    have hβ_zero : β = 0 := by
      have h0 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff 0) hzero_eq
      rw [heckeLiftMF_qExpansionZero_order hp hp3 m s (by omega), HahnSeries.coeff_add,
        HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_sum, ordZero_tMulFormCMF] at h0
      have hsum0 :
          (∑ j ∈ Finset.range (N + 1), ((α j : ℂ) • (formCDivTPowMF j).qExpansionZero).coeff 0) =
            0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [HahnSeries.coeff_smul, smul_eq_mul,
            (ordZero_formCDivTPowMF j).1 0 (by omega), mul_zero]
      rw [hsum0, add_zero] at h0
      have hi27 : -(Complex.I / 27) ≠ 0 := by
        simp [Complex.I_ne_zero]
      exact Rat.cast_injective (α := ℂ)
        ((mul_eq_zero.mp h0.symm |>.resolve_right hi27).trans Rat.cast_zero.symm)
    have hα_lt_zero : ∀ k : ℕ, k < m → α k = 0 := by
      intro k hk
      induction k using Nat.strongRecOn with
      | ind k ihk =>
        by_cases hkN : k ≤ N
        · have hk1 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff ((k : ℤ) + 1)) hzero_eq
          rw [heckeLiftMF_qExpansionZero_order hp hp3 m s (by omega), HahnSeries.coeff_add,
            HahnSeries.coeff_smul, smul_eq_mul, hβ_zero, Rat.cast_zero, zero_mul, zero_add,
            HahnSeries.coeff_sum, Finset.sum_eq_single k] at hk1
          · rw [HahnSeries.coeff_smul, smul_eq_mul, (ordZero_formCDivTPowMF k).2] at hk1
            have hne : -27 * Complex.I * (3 : ℂ) ^ (6 * (k : ℤ)) ≠ 0 := by
              simp [Complex.I_ne_zero, zpow_ne_zero]
            exact Rat.cast_injective (α := ℂ)
              ((mul_eq_zero.mp hk1.symm |>.resolve_right hne).trans Rat.cast_zero.symm)
          · intro j hj hjk
            simp only [HahnSeries.coeff_smul, smul_eq_mul]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · rw [ihk j hlt (by omega), Rat.cast_zero, zero_mul]
            · rw [(ordZero_formCDivTPowMF j).1 ((k : ℤ) + 1) (by omega), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hkN)) hnot
        · exact hαz k (not_le.mp hkN)
    -- Step 3: Conclude `𝒢_{m,s} ≡ 0 (mod p^{4(s+1)})` and hence `ℱ_{m,s} ≡ 0 (mod p^{4(s+1)})`.
    have hG_zero : LaurentCongrMod p (4 * (s + 1)) (heckeLiftQ p hp.pos m s) 0 := by
      rw [hF_eq, hβ_zero, zero_smul, zero_add]
      refine laurentCongrMod_sum_zero hp _ _ fun j _ ↦ ?_
      by_cases hjm : j < m
      · rw [hα_lt_zero j hjm, zero_smul]
        exact laurentCongrMod_refl hp (4 * (s + 1)) 0
      · obtain ⟨c, hc, hαj⟩ := hα_ge_m j (not_lt.mp hjm)
        rw [hαj, mul_comm ((p : ℚ) ^ (4 * (s + 1))) c]
        have h0 : LaurentCongrMod p 0 (cLaurent ℚ / tLaurent ℚ ^ j) 0 :=
          (laurentCongrMod_def _ _ _ _).mpr fun n ↦
            ⟨(cLaurent ℚ / tLaurent ℚ ^ j).coeff n,
              (isPAdicLaurent_def _ _).mp (isPAdicLaurent_cDivTPow hp j) n, by simp⟩
        simpa only [add_zero] using laurentCongrMod_smul_pow_add hp (m := 4 * (s + 1)) hc h0
    exact laurentCongrMod_trans hp (laurentCongrMod_symm hcomp) hG_zero

private theorem int_dvd_of_rat_eq_prime_pow_mul_isPAdicRat {p : ℕ} (hp : Nat.Prime p)
    (k : ℕ) (d : ℤ) {c : ℚ} (hc : IsPAdicRat p c) (h : (d : ℚ) = (p : ℚ) ^ k * c) :
    (p : ℤ) ^ k ∣ d := by
  have hden_pos : (0 : ℤ) < (c.den : ℤ) := Int.natCast_pos.mpr c.pos
  have hq : (d : ℚ) * (c.den : ℚ) = (p : ℚ) ^ k * (c.num : ℚ) := by
    rw [h, mul_assoc, Rat.mul_den_eq_num]
  have hz : d * (c.den : ℤ) = (p : ℤ) ^ k * c.num := by exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ k) (c.den : ℤ) := by
    have hcop_nat : Nat.Coprime p c.den :=
      hp.coprime_iff_not_dvd.mpr ((isPAdicRat_def p c).mp hc)
    exact_mod_cast hcop_nat.pow_left k
  exact hcop.dvd_of_dvd_mul_right ⟨c.num, hz⟩

/-- Alternating-coefficient prime-power tower: for every prime `p ≥ 5` and integers `m, r ≥ 1`,
`B_{m p^r} ≡ B_{m p^{r-1}} (mod p^{4r})` as integers. -/
theorem altHypergeomCubeCoeff_zmodEq_tower {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ a b : ℤ, altHypergeomCubeCoeff (m * p ^ r) = a ∧
      altHypergeomCubeCoeff (m * p ^ (r - 1)) = b ∧
      a ≡ b [ZMOD (p : ℤ) ^ (4 * r)] := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hF0 := sparseDefect_congr_zero hp hp5 m s hm
  obtain ⟨c, hc, hdiff⟩ := (laurentCongrMod_def _ _ _ _).mp hF0 0
  rw [HahnSeries.coeff_zero, sub_zero, sparseDefect_eq_sub, HahnSeries.coeff_sub,
    ← constTerm_def, ← constTerm_def, constTerm_iterate_cartierOp, constTerm_iterate_cartierOp,
    lagrange_buermann_coeff, lagrange_buermann_coeff] at hdiff
  obtain ⟨a, ha⟩ := altHypergeomCubeCoeff_isInt (m * p ^ (s + 1))
  obtain ⟨b, hb⟩ := altHypergeomCubeCoeff_isInt (m * p ^ s)
  have hdiffZ : ((a - b : ℤ) : ℚ) = (p : ℚ) ^ (4 * (s + 1)) * c := by
    rw [Int.cast_sub, ← ha, ← hb, hdiff]
  have hdvd : (p : ℤ) ^ (4 * (s + 1)) ∣ a - b :=
    int_dvd_of_rat_eq_prime_pow_mul_isPAdicRat hp (4 * (s + 1)) (a - b) hc hdiffZ
  refine ⟨a, b, ha, hb, ?_⟩
  exact Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg, neg_sub] using hdvd.neg_right)

/-- **Theorem `thm:main` and Theorem `thm:main-intro` (Full `p^{4r}` supercongruence tower,
integer-congruence form)**: for every prime `p ≥ 5` and integers `m, r ≥ 1`, `A_{m p^r}` and
`A_{m p^{r-1}}` are integers satisfying `A_{m p^r} ≡ A_{m p^{r-1}} (mod p^{4r})`. -/
theorem hypergeomCubeCoeff_zmodEq_tower {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ a b : ℤ, hypergeomCubeCoeff (m * p ^ r) = a ∧
      hypergeomCubeCoeff (m * p ^ (r - 1)) = b ∧
      a ≡ b [ZMOD (p : ℤ) ^ (4 * r)] := by
  obtain ⟨ba, bb, hba, hbb, hcongr⟩ := altHypergeomCubeCoeff_zmodEq_tower hp hp5 hm hr
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨(-1 : ℤ) ^ m * ba, (-1 : ℤ) ^ m * bb, ?_, ?_, ?_⟩
  · have ha1 := hypergeomCubeCoeff_eq_neg_one_pow_mul (m * p ^ r)
    rw [hba] at ha1
    conv_rhs at ha1 => rw [mul_comm m (p ^ r), pow_mul, (hp_odd.pow).neg_one_pow]
    push_cast; exact ha1
  · have hb1 := hypergeomCubeCoeff_eq_neg_one_pow_mul (m * p ^ (r - 1))
    rw [hbb] at hb1
    conv_rhs at hb1 => rw [mul_comm m (p ^ (r - 1)), pow_mul, (hp_odd.pow).neg_one_pow]
    push_cast; exact hb1
  · exact hcongr.mul_left _

/-- **Theorem `thm:main` and Theorem `thm:main-intro` (Full `p^{4r}` supercongruence tower,
difference-divisibility form)**: for every prime `p ≥ 5` and all integers `m, r ≥ 1`,
`A_{m p^r} - A_{m p^{r-1}}` is an integer multiple of `p^{4r}`. -/
theorem hypergeomCubeCoeff_congr_tower {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ k : ℤ, hypergeomCubeCoeff (m * p ^ r) - hypergeomCubeCoeff (m * p ^ (r - 1)) =
      (p : ℚ) ^ (4 * r) * k := by
  obtain ⟨a, b, ha, hb, hcongr⟩ := hypergeomCubeCoeff_zmodEq_tower hp hp5 hm hr
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr.symm
  refine ⟨k, ?_⟩
  rw [ha, hb, ← Int.cast_sub, hk, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Concrete verification at `p = 5`, `m = 1`, `r = 1`: `A_5 - A_1 = 1023750 = 5^4 · 1638`. -/
theorem hypergeomCubeCoeff_five_sub_one_check :
    hypergeomCubeCoeff (1 * 5 ^ 1) - hypergeomCubeCoeff (1 * 5 ^ (1 - 1)) =
      (5 : ℚ) ^ (4 * 1) * (1638 : ℤ) := by
  simp [hypergeomCubeCoeff_five, hypergeomCubeCoeff_one]
  norm_num

end Papers.arxiv_2606_15462
