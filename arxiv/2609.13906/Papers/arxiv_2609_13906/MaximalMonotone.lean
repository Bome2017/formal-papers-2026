module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, "Failure of Rockafellar's
   Sum Conjecture via an Explicit Non-(FPV) Operator", arXiv:2609.13906,
   https://arxiv.org/abs/2609.13906v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13906.Monotonicity

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Maximal Monotonicity of the Explicit Operator on $c_0(\mathbb{N}_0 \times \mathbb{N})$

This module proves Section 5 of `arXiv:2609.13906`: every pair $(z, p) \in X \times X^*$
monotonically related to the graph of $A$ satisfies $p_{0,j} = 0$ for $j \ge 1$ (`\eqref{eq:free}`),
the block recurrence `\eqref{eq:candidaterecurrence}`, the tail formula `\eqref{eq:candidatetail}`,
the scalar inequality `\eqref{eq:scalarineq}`, the exterior condition $|z_{0,0}| > 1$
(`\eqref{eq:outside}`), the exact recovery formulas
`\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}`,
and hence $z \in D$ and $p = Az$. Consequently, `botOperator` is maximally monotone.

## Main declarations

- `Papers.arxiv_2609_13906.pCoord_zero_of_ne_zero`: `\eqref{eq:free}`.
- `Papers.arxiv_2609_13906.pCoord_add_succ`: `\eqref{eq:candidaterecurrence}`.
- `Papers.arxiv_2609_13906.z_eq_tail_pCoord`: `\eqref{eq:candidatetail}`.
- `Papers.arxiv_2609_13906.candidate_scalar_ineq`: `\eqref{eq:scalarineq}`.
- `Papers.arxiv_2609_13906.one_lt_abs_first_coord_of_related`: `\eqref{eq:outside}`.
- `Papers.arxiv_2609_13906.tsum_pCoord_block`,
  `Papers.arxiv_2609_13906.pCoord_zero_zero_eq`,
  `Papers.arxiv_2609_13906.pCoord_eq_botCoord`: recovery formulas
  `\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}`.
- `Papers.arxiv_2609_13906.botOperator_isDualMaximalMonotone`: maximal monotonicity of
  `botOperator`.

## Source correspondence

- `path_fpv_note20260912.tex` (`arXiv:2609.13906`):
  - Section 5, `\eqref{eq:free}`: `pCoord_zero_of_ne_zero`.
  - Section 5, `\eqref{eq:variation}`–`\eqref{eq:candidatetail}`: `pCoord_add_succ`,
    `z_eq_tail_pCoord`.
  - Section 5, `\eqref{eq:summables}`–`\eqref{eq:scalarineq}`: `candidate_scalar_ineq`.
  - Section 5, `\eqref{eq:plus}`–`\eqref{eq:outside}`: `one_lt_abs_first_coord_of_related`.
  - Section 5, `\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}`: `tsum_pCoord_block`,
    `pCoord_zero_zero_eq`, `pCoord_eq_botCoord`, `botOperator_isDualMaximalMonotone`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2609_13906

/-! ### Elementary Helpers for Linear Variations and $\ell^1$ Representatives -/

private lemma eq_zero_of_forall_sub_mul_nonneg {c r : ℝ} (h : ∀ lam : ℝ, 0 ≤ c - lam * r) :
    r = 0 := by
  by_contra hr
  have h1 := h ((|c| + 1) / r)
  have hmul : ((|c| + 1) / r) * r = |c| + 1 := div_mul_cancel₀ _ hr
  rw [hmul] at h1
  have hc : c ≤ |c| := le_abs_self c
  linarith

private noncomputable def dualCoord (p : StrongDual ℝ SpaceX) (i : Index) : ℝ :=
  (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i

private lemma summable_abs_dualCoord (p : StrongDual ℝ SpaceX) :
    Summable (fun i : Index ↦ |dualCoord p i|) := by
  have hmem := (lp.memℓp ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p)).summable
    (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa only [dualCoord, Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using hmem

private lemma summable_dualCoord_block (p : StrongDual ℝ SpaceX) (b : ℕ) :
    Summable (fun j : ℕ ↦ dualCoord p (b, j)) := by
  have hinj : Function.Injective (fun j : ℕ ↦ (b, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  exact (summable_abs_iff.1 (summable_abs_dualCoord p)).comp_injective hinj

private lemma dual_unitVec (p : StrongDual ℝ SpaceX) (b j : ℕ) :
    p (unitVec b j) = dualCoord p (b, j) := by
  have h := ZeroAtInftyContinuousMap.dualEquiv_apply_single
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p) (b, j) (1 : ℝ)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  simpa only [unitVec_def, dualCoord, mul_one] using h

private lemma summable_botCoord_mul {x : SpaceX} (hx : x ∈ botDomain) (w : SpaceX) :
    Summable (fun i : Index ↦ botCoord x i * w i) := by
  refine ((mem_botDomain_iff_abs.1 hx).2.mul_right ‖w‖).of_norm_bounded fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hi : |w i| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs] using ZeroAtInftyContinuousMap.norm_coe_le_norm w i
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

private lemma abs_tsum_dualCoord_block_le (p : StrongDual ℝ SpaceX) (b : ℕ) :
    |∑' j : ℕ, dualCoord p (b + 1, j)| ≤ ∑' i : Index, |dualCoord p i| := by
  have hinj : Function.Injective (fun j : ℕ ↦ (b + 1, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hrow : Summable (fun j : ℕ ↦ |dualCoord p (b + 1, j)|) :=
    (summable_abs_dualCoord p).comp_injective hinj
  have h1 : ‖∑' j : ℕ, dualCoord p (b + 1, j)‖ ≤ ∑' j : ℕ, ‖dualCoord p (b + 1, j)‖ :=
    norm_tsum_le_tsum_norm (hrow.congr fun _ ↦ (Real.norm_eq_abs _).symm)
  simp only [Real.norm_eq_abs] at h1
  have h2 : ∑' j : ℕ, |dualCoord p (b + 1, j)| ≤ ∑' i : Index, |dualCoord p i| :=
    hrow.tsum_le_tsum_of_inj (fun j ↦ (b + 1, j)) hinj (fun _ _ ↦ abs_nonneg _)
      (fun _ ↦ le_rfl) (summable_abs_dualCoord p)
  exact h1.trans h2

private lemma summable_candidate_series (p : StrongDual ℝ SpaceX) {t : ℝ} (ht : 1 < |t|) :
    Summable (fun b : ℕ ↦ (4 : ℝ)⁻¹ ^ (b + 1) *
      ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2) := by
  set B : ℝ := ∑' i : Index, |dualCoord p i|
  have hgeom : Summable (fun b : ℕ ↦ (4 : ℝ)⁻¹ ^ (b + 1) * (2 * (B ^ 2 + 1))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)).comp_injective
      (add_left_injective 1)).mul_right _
  refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun b ↦ ?_
  have hrow := abs_tsum_dualCoord_block_le p b
  have hsq : (∑' j : ℕ, dualCoord p (b + 1, j)) ^ 2 ≤ B ^ 2 := by
    nlinarith [abs_nonneg (∑' j : ℕ, dualCoord p (b + 1, j)),
      sq_abs (∑' j : ℕ, dualCoord p (b + 1, j)), hrow]
  have hinv_le : 1 / |t| ^ (b + 1) ≤ 1 := by
    rw [div_le_one (pow_pos (by linarith) _)]
    exact one_le_pow₀ ht.le
  have hinv_nn : 0 ≤ 1 / |t| ^ (b + 1) := by positivity
  have hsq2 : ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 ≤
      2 * ((∑' j : ℕ, dualCoord p (b + 1, j)) ^ 2 + 1) := by
    nlinarith [sq_nonneg ((∑' j : ℕ, dualCoord p (b + 1, j)) + 1 / |t| ^ (b + 1))]
  have hsq3 : ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 ≤
      2 * (B ^ 2 + 1) := by linarith
  exact mul_le_mul_of_nonneg_left hsq3 (by positivity)

/-! ### Block-Zero Vanishing (`\eqref{eq:free}`) -/

private lemma botCoord_add_smul_unitVec_zero (x : SpaceX) {j : ℕ} (hj : j ≠ 0) (lam : ℝ)
    (i : Index) :
    botCoord (x + lam • unitVec 0 j) i = botCoord x i := by
  rcases i with ⟨b, k⟩
  have h00 : (x + lam • unitVec 0 j) (0, 0) = x (0, 0) := by
    simp [hj.symm]
  by_cases hb : b = 0
  · subst b
    by_cases hk : k = 0
    · subst k
      rw [botCoord_zero_zero, botCoord_zero_zero, h00]
    · rw [botCoord_zero_of_ne_zero _ hk, botCoord_zero_of_ne_zero _ hk]
  · rw [botCoord_of_ne_zero _ hb k, botCoord_of_ne_zero _ hb k, h00]
    have hbk : (x + lam • unitVec 0 j) (b, k) = x (b, k) := by
      simp [hb]
    have hsum : (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * (x + lam • unitVec 0 j) (b, r)) =
        ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * x (b, r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [hb]
    rw [hbk, hsum]

private lemma add_smul_unitVec_zero_mem_botDomain {x : SpaceX} (hx : x ∈ botDomain) {j : ℕ}
    (hj : j ≠ 0) (lam : ℝ) :
    x + lam • unitVec 0 j ∈ botDomain := by
  rw [mem_botDomain_iff] at hx ⊢
  have h00 : (x + lam • unitVec 0 j) (0, 0) = x (0, 0) := by
    simp [hj.symm]
  rw [h00, funext (botCoord_add_smul_unitVec_zero x hj lam)]
  exact hx

/-- Block-zero vanishing `\eqref{eq:free}`: if $(z, p)$ is monotonically related to
$\mathrm{gra}(A)$, then $p_{0,j} = 0$ for every $j \ge 1$. -/
theorem pCoord_zero_of_ne_zero {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {j : ℕ} (hj : j ≠ 0) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (0, j) = 0 := by
  change dualCoord p (0, j) = 0
  let x : SpaceX := examplePoint 2
  have hx : x ∈ botDomain := examplePoint_mem_botDomain (by norm_num)
  refine eq_zero_of_forall_sub_mul_nonneg
    (c := (p - botFunctional x hx) (z - x)) fun lam ↦ ?_
  have hx' : x + lam • unitVec 0 j ∈ botDomain := add_smul_unitVec_zero_mem_botDomain hx hj lam
  have hfunc_eq : botFunctional (x + lam • unitVec 0 j) hx' = botFunctional x hx := by
    ext y
    rw [botFunctional_apply, botFunctional_apply]
    simp only [botCoord_add_smul_unitVec_zero x hj lam]
  have hstep := hrel (mem_botOperator_iff.2 ⟨hx', rfl⟩)
  rw [hfunc_eq] at hstep
  have hdecomp : (p - botFunctional x hx) (z - (x + lam • unitVec 0 j)) =
      (p - botFunctional x hx) (z - x) - lam * dualCoord p (0, j) := by
    have hvec : z - (x + lam • unitVec 0 j) = (z - x) - lam • unitVec 0 j := by abel
    rw [hvec, map_sub, map_smul, smul_eq_mul, sub_apply, sub_apply, botFunctional_unitVec,
      botCoord_zero_of_ne_zero x hj, sub_zero, dual_unitVec]
  rwa [hdecomp] at hstep

/-! ### Within-Block Variation (`\eqref{eq:variation}`) and Candidate Recurrence -/

private lemma botCoord_add_smul_pair (x : SpaceX) {b : ℕ} (hb : b ≠ 0) (j : ℕ) (lam : ℝ)
    (i : Index) :
    botCoord (x + lam • (unitVec b j + unitVec b (j + 1))) i =
      botCoord x i +
        if i = (b, j) then lam * (4 : ℝ) ^ b
        else if i = (b, j + 1) then -(lam * (4 : ℝ) ^ b)
        else 0 := by
  let v : SpaceX := unitVec b j + unitVec b (j + 1)
  change botCoord (x + lam • v) i = _
  rcases i with ⟨b', k⟩
  have hv_apply : ∀ b'' r : ℕ,
      v (b'', r) =
        (if b'' = b ∧ r = j then 1 else 0) + (if b'' = b ∧ r = j + 1 then 1 else 0) := by
    intro b'' r
    simp [v]
  have h00 : (x + lam • v) (0, 0) = x (0, 0) := by
    simp [hv_apply, hb.symm]
  by_cases hb' : b' = 0
  · subst b'
    have hne1 : ((0, k) : Index) ≠ (b, j) := by simp [Ne.symm hb]
    have hne2 : ((0, k) : Index) ≠ (b, j + 1) := by simp [Ne.symm hb]
    simp only [hne1, hne2, ↓reduceIte, add_zero]
    by_cases hk : k = 0
    · subst k
      rw [botCoord_zero_zero, botCoord_zero_zero, h00]
    · rw [botCoord_zero_of_ne_zero _ hk, botCoord_zero_of_ne_zero _ hk]
  · by_cases hbb' : b' = b
    · subst b'
      rw [botCoord_of_ne_zero _ hb k, botCoord_of_ne_zero _ hb k, h00]
      by_cases hkj : k < j
      · have hne1 : ((b, k) : Index) ≠ (b, j) := by simp [hkj.ne]
        have hne2 : ((b, k) : Index) ≠ (b, j + 1) := by simp [show k ≠ j + 1 by omega]
        simp only [hne1, hne2, ↓reduceIte, add_zero]
        have hbk : (x + lam • v) (b, k) = x (b, k) := by
          simp [hv_apply, hkj.ne, show k ≠ j + 1 by omega]
        have hsum : (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * (x + lam • v) (b, r)) =
            ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * x (b, r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r < k := Finset.mem_range.1 hr
          simp [hv_apply, show r ≠ j by omega, show r ≠ j + 1 by omega]
        rw [hbk, hsum]
      · by_cases heq1 : k = j
        · subst k
          simp only [↓reduceIte]
          have hbk : (x + lam • v) (b, j) = x (b, j) + lam := by
            simp [hv_apply]
          have hsum : (∑ r ∈ Finset.range j, (-1 : ℝ) ^ (j - r) * (x + lam • v) (b, r)) =
              ∑ r ∈ Finset.range j, (-1 : ℝ) ^ (j - r) * x (b, r) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrj : r < j := Finset.mem_range.1 hr
            simp [hv_apply, hrj.ne, show r ≠ j + 1 by omega]
          rw [hbk, hsum]
          ring
        · by_cases heq2 : k = j + 1
          · subst k
            have hne1 : ((b, j + 1) : Index) ≠ (b, j) := by simp
            simp only [hne1, ↓reduceIte]
            have hbk : (x + lam • v) (b, j + 1) = x (b, j + 1) + lam := by
              simp [hv_apply]
            have hsum :
                (∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j + 1 - r) * (x + lam • v) (b, r)) =
                (∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j + 1 - r) * x (b, r)) - lam := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have hpref :
                  (∑ r ∈ Finset.range j, (-1 : ℝ) ^ (j + 1 - r) * (x + lam • v) (b, r)) =
                  ∑ r ∈ Finset.range j, (-1 : ℝ) ^ (j + 1 - r) * x (b, r) := by
                refine Finset.sum_congr rfl fun r hr ↦ ?_
                have hrj : r < j := Finset.mem_range.1 hr
                simp [hv_apply, hrj.ne, show r ≠ j + 1 by omega]
              have hlast_idx : j + 1 - j = 1 := by omega
              have hlast : (-1 : ℝ) ^ (j + 1 - j) * (x + lam • v) (b, j) =
                  (-1 : ℝ) ^ (j + 1 - j) * x (b, j) - lam := by
                rw [hlast_idx, pow_one]
                simp [hv_apply]
                ring
              rw [hpref, hlast]
              ring
            rw [hbk, hsum]
            ring
          · have hk_gt : j + 1 < k := by omega
            have hne1 : ((b, k) : Index) ≠ (b, j) := by simp [heq1]
            have hne2 : ((b, k) : Index) ≠ (b, j + 1) := by simp [heq2]
            simp only [hne1, hne2, ↓reduceIte, add_zero]
            have hbk : (x + lam • v) (b, k) = x (b, k) := by
              simp [hv_apply, heq1, heq2]
            have hsum : (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * (x + lam • v) (b, r)) =
                ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * x (b, r) := by
              have hdiff :
                  (∑ r ∈ Finset.range k,
                    ((-1 : ℝ) ^ (k - r) * (x + lam • v) (b, r) -
                      (-1 : ℝ) ^ (k - r) * x (b, r))) = 0 := by
                let d : ℕ → ℝ := fun r ↦
                  (-1 : ℝ) ^ (k - r) * (x + lam • v) (b, r) - (-1 : ℝ) ^ (k - r) * x (b, r)
                change ∑ r ∈ Finset.range k, d r = 0
                have hj_mem : j ∈ Finset.range k := Finset.mem_range.2 (by omega)
                have hj1_mem : j + 1 ∈ (Finset.range k).erase j :=
                  Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hk_gt⟩
                rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj1_mem]
                have hrest : ∑ r ∈ ((Finset.range k).erase j).erase (j + 1), d r = 0 := by
                  refine Finset.sum_eq_zero fun r hr ↦ ?_
                  simp only [Finset.mem_erase, Finset.mem_range] at hr
                  simp [d, hv_apply, hr.1, hr.2.1]
                have hdj : d j = (-1 : ℝ) ^ (k - j) * lam := by
                  simp [d, hv_apply]
                  ring
                have hdj1 : d (j + 1) = (-1 : ℝ) ^ (k - (j + 1)) * lam := by
                  simp [d, hv_apply]
                  ring
                have hexp : k - j = (k - (j + 1)) + 1 := by omega
                rw [hrest, add_zero, hdj, hdj1, hexp, pow_succ]
                ring
              rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
              exact hdiff
            rw [hbk, hsum]
    · have hne1 : ((b', k) : Index) ≠ (b, j) := by simp [hbb']
      have hne2 : ((b', k) : Index) ≠ (b, j + 1) := by simp [hbb']
      simp only [hne1, hne2, ↓reduceIte, add_zero]
      rw [botCoord_of_ne_zero _ hb' k, botCoord_of_ne_zero _ hb' k, h00]
      have hbk : (x + lam • v) (b', k) = x (b', k) := by
        simp [hv_apply, hbb']
      have hsum : (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * (x + lam • v) (b', r)) =
          ∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * x (b', r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [hv_apply, hbb']
      rw [hbk, hsum]

private lemma add_smul_pair_mem_botDomain {x : SpaceX} (hx : x ∈ botDomain) {b : ℕ}
    (hb : b ≠ 0) (j : ℕ) (lam : ℝ) :
    x + lam • (unitVec b j + unitVec b (j + 1)) ∈ botDomain := by
  rw [mem_botDomain_iff] at hx ⊢
  have h00 : (x + lam • (unitVec b j + unitVec b (j + 1))) (0, 0) = x (0, 0) := by
    simp [hb.symm]
  refine ⟨by rw [h00]; exact hx.1, ?_⟩
  rw [funext (botCoord_add_smul_pair x hb j lam)]
  refine hx.2.add (summable_of_ne_finset_zero (s := {(b, j), (b, j + 1)}) fun i hi ↦ ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  simp [hi.1, hi.2]

private lemma pCoord_add_succ_aux {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0)
    (j : ℕ) :
    dualCoord p (b, j) + dualCoord p (b, j + 1) = (4 : ℝ) ^ b * (z (b, j + 1) - z (b, j)) := by
  let x : SpaceX := examplePoint 2
  have hx : x ∈ botDomain := examplePoint_mem_botDomain (by norm_num)
  let v : SpaceX := unitVec b j + unitVec b (j + 1)
  have hlin : dualCoord p (b, j) + dualCoord p (b, j + 1) +
      (4 : ℝ) ^ b * (z (b, j) - z (b, j + 1)) = 0 := by
    refine eq_zero_of_forall_sub_mul_nonneg (c := (p - botFunctional x hx) (z - x)) fun lam ↦ ?_
    have hx' : x + lam • v ∈ botDomain := add_smul_pair_mem_botDomain hx hb j lam
    have hfunc_apply (w : SpaceX) :
        botFunctional (x + lam • v) hx' w =
          botFunctional x hx w + lam * (4 : ℝ) ^ b * (w (b, j) - w (b, j + 1)) := by
      rw [botFunctional_apply, botFunctional_apply, funext (botCoord_add_smul_pair x hb j lam)]
      have hsumm1 : Summable (fun i : Index ↦ botCoord x i * w i) := summable_botCoord_mul hx w
      have hsumm2 : Summable (fun i : Index ↦
          (if i = (b, j) then lam * (4 : ℝ) ^ b
            else if i = (b, j + 1) then -(lam * (4 : ℝ) ^ b) else 0) * w i) := by
        refine summable_of_ne_finset_zero (s := {(b, j), (b, j + 1)}) fun i hi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2]
      have hdistrib : (fun i : Index ↦
          (botCoord x i + if i = (b, j) then lam * (4 : ℝ) ^ b
            else if i = (b, j + 1) then -(lam * (4 : ℝ) ^ b) else 0) * w i) =
          (fun i : Index ↦ botCoord x i * w i +
            (if i = (b, j) then lam * (4 : ℝ) ^ b
              else if i = (b, j + 1) then -(lam * (4 : ℝ) ^ b) else 0) * w i) := by
        funext i
        ring
      rw [hdistrib, hsumm1.tsum_add hsumm2]
      congr 1
      rw [tsum_eq_sum (s := {(b, j), (b, j + 1)})]
      · have hne : ((b, j) : Index) ≠ (b, j + 1) := by simp
        rw [Finset.sum_pair hne]
        simp only [↓reduceIte, hne.symm]
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2]
    have hstep := hrel (mem_botOperator_iff.2 ⟨hx', rfl⟩)
    have hvec : z - (x + lam • v) = (z - x) - lam • v := by abel
    have hv_bj : v (b, j) = 1 := by simp [v]
    have hv_bj1 : v (b, j + 1) = 1 := by simp [v]
    have hrec := botCoord_add_succ x hb j
    have hdecomp : (p - botFunctional (x + lam • v) hx') (z - (x + lam • v)) =
        (p - botFunctional x hx) (z - x) -
          lam * (dualCoord p (b, j) + dualCoord p (b, j + 1) +
            (4 : ℝ) ^ b * (z (b, j) - z (b, j + 1))) := by
      rw [sub_apply, hfunc_apply, hvec, map_sub, map_smul, smul_eq_mul,
        map_sub (botFunctional x hx), map_smul (botFunctional x hx), smul_eq_mul,
        sub_apply (z - x), sub_apply (z - x), smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        sub_apply z x (b, j), sub_apply z x (b, j + 1), sub_apply]
      have hpv : p v = dualCoord p (b, j) + dualCoord p (b, j + 1) := by
        simp only [v, map_add, dual_unitVec]
      have hfxv : botFunctional x hx v = botCoord x (b, j) + botCoord x (b, j + 1) := by
        simp only [v, map_add, botFunctional_unitVec]
      rw [hpv, hfxv, hv_bj, hv_bj1]
      have halg : lam * (4 : ℝ) ^ b *
          (z (b, j) - x (b, j) - lam * 1 - (z (b, j + 1) - x (b, j + 1) - lam * 1)) =
          lam * ((4 : ℝ) ^ b * (z (b, j) - z (b, j + 1))) +
            lam * ((4 : ℝ) ^ b * (x (b, j + 1) - x (b, j))) := by ring
      rw [halg, ← hrec]
      ring
    rwa [hdecomp] at hstep
  linarith

/-- Candidate block recurrence `\eqref{eq:candidaterecurrence}`: for every $b \ge 1$ and $j \ge 0$,
$p_{b,j} + p_{b,j+1} = 4^b (z_{b,j+1} - z_{b,j})$. -/
theorem pCoord_add_succ {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0)
    (j : ℕ) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j) +
        (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j + 1) =
      (4 : ℝ) ^ b * (z (b, j + 1) - z (b, j)) :=
  pCoord_add_succ_aux hrel hb j

private lemma partial_sum_pCoord_recurrence {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0)
    (j n : ℕ) :
    dualCoord p (b, j) +
      2 * ∑ m ∈ Finset.range n, dualCoord p (b, j + 1 + m) +
      dualCoord p (b, j + 1 + n) =
      (4 : ℝ) ^ b * (z (b, j + 1 + n) - z (b, j)) := by
  induction n with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] using
      pCoord_add_succ_aux hrel hb j
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep := pCoord_add_succ_aux hrel hb (j + 1 + n)
    have hidx : j + 1 + n + 1 = j + 1 + (n + 1) := by omega
    rw [hidx] at hstep
    linarith

private lemma z_eq_tail_pCoord_aux {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0)
    (j : ℕ) :
    z (b, j) =
      -((4 : ℝ)⁻¹ ^ b) * (dualCoord p (b, j) + 2 * ∑' m : ℕ, dualCoord p (b, j + 1 + m)) := by
  have hsum_shift : Summable (fun m : ℕ ↦ dualCoord p (b, j + 1 + m)) := by
    have h := (summable_nat_add_iff (j + 1)).2 (summable_dualCoord_block p b)
    simpa only [Nat.add_comm _ (j + 1)] using h
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ dualCoord p (b, j) +
        2 * ∑ m ∈ Finset.range n, dualCoord p (b, j + 1 + m) +
        dualCoord p (b, j + 1 + n))
      atTop (𝓝 (dualCoord p (b, j) + 2 * ∑' m : ℕ, dualCoord p (b, j + 1 + m) + 0)) := by
    refine (tendsto_const_nhds.add
      (tendsto_const_nhds.mul hsum_shift.hasSum.tendsto_sum_nat)).add ?_
    exact hsum_shift.tendsto_atTop_zero
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ (4 : ℝ) ^ b * (z (b, j + 1 + n) - z (b, j)))
      atTop (𝓝 ((4 : ℝ) ^ b * (0 - z (b, j)))) := by
    have hz_shift : Tendsto (fun n : ℕ ↦ z (b, j + 1 + n)) atTop (𝓝 0) := by
      have h1 : (fun n : ℕ ↦ z (b, j + 1 + n)) =
          (fun m : ℕ ↦ z (b, m)) ∘ (fun n : ℕ ↦ n + (j + 1)) := by
        funext n
        simp only [Function.comp_apply]
        refine congrArg z (Prod.ext rfl (by omega))
      rw [h1]
      exact (tendsto_coord_atTop z b).comp (tendsto_add_atTop_nat (j + 1))
    exact tendsto_const_nhds.mul (hz_shift.sub tendsto_const_nhds)
  have heq_fn :
      (fun n : ℕ ↦ dualCoord p (b, j) +
        2 * ∑ m ∈ Finset.range n, dualCoord p (b, j + 1 + m) +
        dualCoord p (b, j + 1 + n)) =
      (fun n : ℕ ↦ (4 : ℝ) ^ b * (z (b, j + 1 + n) - z (b, j))) :=
    funext (partial_sum_pCoord_recurrence hrel hb j)
  rw [heq_fn] at hlim_lhs
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_rhs
  simp only [add_zero, zero_sub, mul_neg] at heq_lim
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ b := pow_pos (by norm_num) b
  have hmul : (4 : ℝ) ^ b * z (b, j) =
      -(dualCoord p (b, j) + 2 * ∑' m : ℕ, dualCoord p (b, j + 1 + m)) := by linarith
  calc
    z (b, j) = ((4 : ℝ) ^ b)⁻¹ * ((4 : ℝ) ^ b * z (b, j)) := by
      rw [inv_mul_cancel_left₀ h4pos.ne']
    _ = -((4 : ℝ)⁻¹ ^ b) *
          (dualCoord p (b, j) + 2 * ∑' m : ℕ, dualCoord p (b, j + 1 + m)) := by
      rw [hmul, inv_pow, neg_mul, mul_neg]

/-- Candidate tail formula `\eqref{eq:candidatetail}`: for every $b \ge 1$ and $j \ge 0$,
$z_{b,j} = -4^{-b} \bigl(p_{b,j} + 2 \sum_{k > j} p_{b,k}\bigr)$. -/
theorem z_eq_tail_pCoord {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0)
    (j : ℕ) :
    z (b, j) =
      -((4 : ℝ)⁻¹ ^ b) *
        ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j) +
          2 * ∑' m : ℕ,
            (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j + 1 + m)) :=
  z_eq_tail_pCoord_aux hrel hb j

/-! ### Scalar Inequality (`\eqref{eq:scalarineq}`) and Exterior Condition (`\eqref{eq:outside}`) -/

private lemma pairing_candidate_sub {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {x : SpaceX}
    (hx : x ∈ botDomain) :
    (p - botFunctional x hx) (z - x) =
      (z (0, 0) - x (0, 0)) * (dualCoord p (0, 0) - x (0, 0) + (SignType.sign (x (0, 0)) : ℝ)) -
        ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |x (0, 0)| ^ (b + 1)) ^ 2 := by
  rw [strongDual_sub_apply_eq_tsum]
  have hrep : (fun i : Index ↦
      ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i -
        (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm (botFunctional x hx) i) *
        (z - x) i) =
      (fun i : Index ↦ (dualCoord p i - botCoord x i) * (z i - x i)) := by
    funext i
    rw [dualEquiv_symm_botFunctional, botL1_apply]
    rfl
  rw [hrep]
  let q : Index → ℝ := fun i ↦ dualCoord p i - botCoord x i
  have hq_abs : Summable (fun i : Index ↦ |q i|) := by
    refine ((summable_abs_dualCoord p).add (mem_botDomain_iff_abs.1 hx).2).of_norm_bounded
      fun i ↦ ?_
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_sub (dualCoord p i) (botCoord x i)
  have hterm_sum : Summable (fun i : Index ↦ q i * (z i - x i)) := by
    have hbdd : BddAbove (Set.range fun i : Index ↦ ‖z i - x i‖) := by
      refine ⟨‖z - x‖, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (z - x) i
    obtain ⟨M, hM⟩ := hbdd
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM ⟨(0, 0), rfl⟩)
    refine (hq_abs.mul_right M).of_norm_bounded fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hi : |z i - x i| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM ⟨i, rfl⟩
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hprod_cond := (summable_prod_of_nonneg (f := fun i : Index ↦ |q i * (z i - x i)|)
    (fun _ ↦ abs_nonneg _)).1 (summable_abs_iff.2 hterm_sum)
  have houter : Summable (fun b : ℕ ↦ ∑' j : ℕ, q (b, j) * (z (b, j) - x (b, j))) := by
    refine hprod_cond.2.of_norm_bounded fun b ↦ ?_
    calc
      ‖∑' j : ℕ, q (b, j) * (z (b, j) - x (b, j))‖ ≤
          ∑' j : ℕ, ‖q (b, j) * (z (b, j) - x (b, j))‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hprod_cond.1 b)
      _ = ∑' j : ℕ, |q (b, j) * (z (b, j) - x (b, j))| := by
        simp only [Real.norm_eq_abs]
  have hiter : ∑' i : Index, (dualCoord p i - botCoord x i) * (z i - x i) =
      ∑' b : ℕ, ∑' j : ℕ, q (b, j) * (z (b, j) - x (b, j)) :=
    hterm_sum.tsum_prod
  have hb0 : ∑' j : ℕ, q (0, j) * (z (0, j) - x (0, j)) =
      (z (0, 0) - x (0, 0)) * (dualCoord p (0, 0) - x (0, 0) + (SignType.sign (x (0, 0)) : ℝ)) := by
    have hrow0 : Summable (fun j : ℕ ↦ q (0, j) * (z (0, j) - x (0, j))) :=
      summable_abs_iff.1 (hprod_cond.1 0)
    rw [hrow0.tsum_eq_zero_add]
    have hrest : ∑' m : ℕ, q (0, m + 1) * (z (0, m + 1) - x (0, m + 1)) = 0 := by
      have hfn : (fun m : ℕ ↦ q (0, m + 1) * (z (0, m + 1) - x (0, m + 1))) = fun _ ↦ 0 := by
        funext m
        have hp0 : dualCoord p (0, m + 1) = 0 :=
          pCoord_zero_of_ne_zero hrel (Nat.succ_ne_zero m)
        simp [q, hp0, botCoord_zero_of_ne_zero x (Nat.succ_ne_zero m)]
      rw [hfn, tsum_zero]
    rw [hrest, add_zero]
    simp only [q, botCoord_zero_zero]
    ring
  have hb_succ (b : ℕ) :
      ∑' j : ℕ, q (b + 1, j) * (z (b + 1, j) - x (b + 1, j)) =
        -((4 : ℝ)⁻¹ ^ (b + 1) *
          ∑' j : ℕ, (q (b + 1, j) + 2 * ∑' m : ℕ, q (b + 1, j + 1 + m)) * q (b + 1, j)) := by
    have hterm_eq :
        (fun j : ℕ ↦ q (b + 1, j) * (z (b + 1, j) - x (b + 1, j))) =
        (fun j : ℕ ↦ -((4 : ℝ)⁻¹ ^ (b + 1)) *
          ((q (b + 1, j) + 2 * ∑' m : ℕ, q (b + 1, j + 1 + m)) * q (b + 1, j))) := by
      funext j
      rw [z_eq_tail_pCoord_aux hrel (Nat.succ_ne_zero b) j,
        x_eq_tail_botCoord hx (Nat.succ_ne_zero b) j]
      have hp_s : Summable (fun m : ℕ ↦ dualCoord p (b + 1, j + 1 + m)) := by
        have h := (summable_nat_add_iff (j + 1)).2 (summable_dualCoord_block p (b + 1))
        simpa only [Nat.add_comm _ (j + 1)] using h
      have hx_s : Summable (fun m : ℕ ↦ botCoord x (b + 1, j + 1 + m)) := by
        have h := (summable_nat_add_iff (j + 1)).2 (summable_botCoord_block hx (b + 1))
        simpa only [Nat.add_comm _ (j + 1)] using h
      have hq_tsum : (∑' m : ℕ, q (b + 1, j + 1 + m)) =
          (∑' m : ℕ, dualCoord p (b + 1, j + 1 + m)) -
            ∑' m : ℕ, botCoord x (b + 1, j + 1 + m) :=
        hp_s.tsum_sub hx_s
      dsimp only [q] at hq_tsum ⊢
      rw [hq_tsum]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hterm_eq, tsum_mul_left, neg_mul]
  have hblock_sq (b : ℕ) :
      (∑' j : ℕ, q (b + 1, j)) ^ 2 =
        ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |x (0, 0)| ^ (b + 1)) ^ 2 := by
    have hq_tsum : (∑' j : ℕ, q (b + 1, j)) =
        (∑' j : ℕ, dualCoord p (b + 1, j)) - ∑' j : ℕ, botCoord x (b + 1, j) :=
      (summable_dualCoord_block p (b + 1)).tsum_sub (summable_botCoord_block hx (b + 1))
    rw [hq_tsum, tsum_botCoord_block hx (Nat.succ_ne_zero b)]
  rw [hiter, houter.tsum_eq_zero_add, hb0]
  simp_rw [hb_succ, tsum_neg]
  rw [weighted_energy_identity hq_abs]
  simp_rw [hblock_sq]
  ring

private lemma candidate_scalar_ineq_aux {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {t : ℝ} (ht : 1 < |t|) :
    ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 ≤
      (z (0, 0) - t) * (dualCoord p (0, 0) - t + (SignType.sign t : ℝ)) := by
  have hx : examplePoint t ∈ botDomain := examplePoint_mem_botDomain ht
  have hstep := hrel (mem_botOperator_iff.2 ⟨hx, rfl⟩)
  rw [pairing_candidate_sub hrel hx, examplePoint_zero_zero ht] at hstep
  linarith

/-- Scalar inequality `\eqref{eq:scalarineq}`: for every real $t$ with $|t| > 1$,
$\sum_{b \ge 1} 4^{-b} \bigl(\sum_{j \ge 0} p_{b,j} - |t|^{-b}\bigr)^2 \le
(z_{0,0} - t)(p_{0,0} - t + \mathrm{sgn}(t))$. -/
theorem candidate_scalar_ineq {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {t : ℝ} (ht : 1 < |t|) :
    ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        ((∑' j : ℕ, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b + 1, j)) -
          1 / |t| ^ (b + 1)) ^ 2 ≤
      (z (0, 0) - t) *
        ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (0, 0) - t +
          (SignType.sign t : ℝ)) :=
  candidate_scalar_ineq_aux hrel ht

private lemma tendsto_finset_range_sum {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ b : ℕ, Tendsto (fun n : ℕ ↦ f n b) atTop (𝓝 (g b))) (N : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ b ∈ Finset.range N, f n b) atTop
      (𝓝 (∑ b ∈ Finset.range N, g b)) := by
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using tendsto_const_nhds
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (h N)

/-- Exterior condition `\eqref{eq:outside}`: if $(z, p)$ is monotonically related to
$\mathrm{gra}(A)$, then $|z_{0,0}| > 1$. -/
theorem one_lt_abs_first_coord_of_related {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) :
    1 < |z (0, 0)| := by
  by_contra hle
  push Not at hle
  have hz_bounds : -1 ≤ z (0, 0) ∧ z (0, 0) ≤ 1 := abs_le.1 hle
  have hfin_le (t : ℝ) (ht : 1 < |t|) (N : ℕ) :
      ∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 ≤
        (z (0, 0) - t) * (dualCoord p (0, 0) - t + (SignType.sign t : ℝ)) :=
    ((summable_candidate_series p ht).sum_le_tsum (Finset.range N)
      (fun _ _ ↦ by positivity)).trans (candidate_scalar_ineq_aux hrel ht)
  have hplus (N : ℕ) :
      ∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1) ^ 2 ≤
        (z (0, 0) - 1) * dualCoord p (0, 0) := by
    let t : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    have ht_gt (n : ℕ) : 1 < t n := by
      dsimp only [t]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have ht_abs (n : ℕ) : |t n| = t n := abs_of_pos (by linarith [ht_gt n])
    have ht_tendsto : Tendsto t atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlhs_tendsto : Tendsto
        (fun n : ℕ ↦ ∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t n| ^ (b + 1)) ^ 2)
        atTop
        (𝓝 (∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1) ^ 2)) := by
      refine tendsto_finset_range_sum (fun b ↦ tendsto_const_nhds.mul ?_) N
      have h1 : Tendsto (fun n : ℕ ↦ 1 / |t n| ^ (b + 1)) atTop (𝓝 (1 / (1 : ℝ) ^ (b + 1))) := by
        simp_rw [ht_abs]
        exact tendsto_const_nhds.div (ht_tendsto.pow (b + 1)) (by norm_num)
      rw [one_pow, div_one] at h1
      exact (tendsto_const_nhds.sub h1).pow 2
    have hrhs_tendsto : Tendsto
        (fun n : ℕ ↦ (z (0, 0) - t n) * (dualCoord p (0, 0) - t n + (SignType.sign (t n) : ℝ)))
        atTop
        (𝓝 ((z (0, 0) - 1) * dualCoord p (0, 0))) := by
      have heq : (fun n : ℕ ↦ (z (0, 0) - t n) *
          (dualCoord p (0, 0) - t n + (SignType.sign (t n) : ℝ))) =
          (fun n : ℕ ↦ (z (0, 0) - t n) * (dualCoord p (0, 0) - t n + 1)) := by
        funext n
        rw [sign_pos (by linarith [ht_gt n]), SignType.coe_one]
      rw [heq]
      have h1 : Tendsto (fun n : ℕ ↦ z (0, 0) - t n) atTop (𝓝 (z (0, 0) - 1)) :=
        tendsto_const_nhds.sub ht_tendsto
      have h2 : Tendsto (fun n : ℕ ↦ dualCoord p (0, 0) - t n + 1) atTop
          (𝓝 (dualCoord p (0, 0) - 1 + 1)) :=
        (tendsto_const_nhds.sub ht_tendsto).add tendsto_const_nhds
      rw [sub_add_cancel] at h2
      exact h1.mul h2
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (Eventually.of_forall fun n ↦ hfin_le (t n) (by rw [ht_abs]; exact ht_gt n) N)
  have hminus (N : ℕ) :
      ∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1) ^ 2 ≤
        (z (0, 0) + 1) * dualCoord p (0, 0) := by
    let s : ℕ → ℝ := fun n ↦ -1 - 1 / ((n : ℝ) + 1)
    have hs_lt (n : ℕ) : s n < -1 := by
      dsimp only [s]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hs_abs (n : ℕ) : |s n| = 1 + 1 / ((n : ℝ) + 1) := by
      rw [abs_of_neg (by linarith [hs_lt n])]
      dsimp only [s]
      ring
    have hs_tendsto : Tendsto s atTop (𝓝 (-1)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have habs_tendsto : Tendsto (fun n : ℕ ↦ |s n|) atTop (𝓝 1) := by
      simp_rw [hs_abs]
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlhs_tendsto : Tendsto
        (fun n : ℕ ↦ ∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |s n| ^ (b + 1)) ^ 2)
        atTop
        (𝓝 (∑ b ∈ Finset.range N, (4 : ℝ)⁻¹ ^ (b + 1) *
          ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1) ^ 2)) := by
      refine tendsto_finset_range_sum (fun b ↦ tendsto_const_nhds.mul ?_) N
      have h1 : Tendsto (fun n : ℕ ↦ 1 / |s n| ^ (b + 1)) atTop (𝓝 (1 / (1 : ℝ) ^ (b + 1))) :=
        tendsto_const_nhds.div (habs_tendsto.pow (b + 1)) (by norm_num)
      rw [one_pow, div_one] at h1
      exact (tendsto_const_nhds.sub h1).pow 2
    have hrhs_tendsto : Tendsto
        (fun n : ℕ ↦ (z (0, 0) - s n) * (dualCoord p (0, 0) - s n + (SignType.sign (s n) : ℝ)))
        atTop
        (𝓝 ((z (0, 0) + 1) * dualCoord p (0, 0))) := by
      have heq : (fun n : ℕ ↦ (z (0, 0) - s n) *
          (dualCoord p (0, 0) - s n + (SignType.sign (s n) : ℝ))) =
          (fun n : ℕ ↦ (z (0, 0) - s n) * (dualCoord p (0, 0) - s n - 1)) := by
        funext n
        rw [sign_neg (by linarith [hs_lt n]), SignType.coe_neg, SignType.coe_one]
        ring
      rw [heq]
      have hlim1 : Tendsto (fun n : ℕ ↦ z (0, 0) - s n) atTop (𝓝 (z (0, 0) + 1)) := by
        simpa only [sub_neg_eq_add] using tendsto_const_nhds.sub hs_tendsto
      have hlim2 : Tendsto (fun n : ℕ ↦ dualCoord p (0, 0) - s n - 1) atTop
          (𝓝 (dualCoord p (0, 0))) := by
        have h : Tendsto (fun n : ℕ ↦ dualCoord p (0, 0) - s n - 1) atTop
            (𝓝 (dualCoord p (0, 0) - (-1) - 1)) :=
          (tendsto_const_nhds.sub hs_tendsto).sub tendsto_const_nhds
        convert h using 2
        ring
      exact hlim1.mul hlim2
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
      (Eventually.of_forall fun n ↦
        hfin_le (s n) (by rw [hs_abs]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) N)
  have hall_one (b : ℕ) : (∑' j : ℕ, dualCoord p (b + 1, j)) = 1 := by
    have hsum_zero :
        ∑ k ∈ Finset.range (b + 1), (4 : ℝ)⁻¹ ^ (k + 1) *
          ((∑' j : ℕ, dualCoord p (k + 1, j)) - 1) ^ 2 = 0 := by
      have hp1 := mul_le_mul_of_nonneg_left (hplus (b + 1)) (by linarith : 0 ≤ (1 + z (0, 0)) / 2)
      have hm1 := mul_le_mul_of_nonneg_left (hminus (b + 1)) (by linarith : 0 ≤ (1 - z (0, 0)) / 2)
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range (b + 1), (4 : ℝ)⁻¹ ^ (k + 1) *
          ((∑' j : ℕ, dualCoord p (k + 1, j)) - 1) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).1 hsum_zero b
      (Finset.mem_range.2 (Nat.lt_succ_self b))
    have h4ne : (4 : ℝ)⁻¹ ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases mul_eq_zero.1 hterm with hzero | hsq
    · exact absurd hzero h4ne
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  have hrow_abs_sum : Summable (fun b : ℕ ↦ ∑' j : ℕ, |dualCoord p (b + 1, j)|) := by
    have hprod := (summable_prod_of_nonneg (f := fun i : Index ↦ |dualCoord p i|)
      (fun _ ↦ abs_nonneg _)).1 (summable_abs_dualCoord p)
    exact (summable_nat_add_iff 1).2 hprod.2
  have hge_one (b : ℕ) : 1 ≤ ∑' j : ℕ, |dualCoord p (b + 1, j)| := by
    have hinj : Function.Injective (fun j : ℕ ↦ (b + 1, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    have hrow : Summable (fun j : ℕ ↦ |dualCoord p (b + 1, j)|) :=
      (summable_abs_dualCoord p).comp_injective hinj
    have h1 : ‖∑' j : ℕ, dualCoord p (b + 1, j)‖ ≤ ∑' j : ℕ, ‖dualCoord p (b + 1, j)‖ :=
      norm_tsum_le_tsum_norm (hrow.congr fun _ ↦ (Real.norm_eq_abs _).symm)
    simp only [Real.norm_eq_abs, hall_one b, abs_one] at h1
    exact h1
  have htend_zero := hrow_abs_sum.tendsto_atTop_zero
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 htend_zero) (1 / 2) (by norm_num))
  have hsmall := hB B le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hsmall
  linarith [hge_one B]

/-! ### Exact Coordinate Recovery (`\eqref{eq:recoveredsums}`–`\eqref{eq:recoveredformula}`) -/

/-- Recovered block sums `\eqref{eq:recoveredsums}`: for every $b \ge 1$,
$\sum_{j \ge 0} p_{b,j} = |z_{0,0}|^{-b}$. -/
theorem tsum_pCoord_block {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) {b : ℕ} (hb : b ≠ 0) :
    (∑' j : ℕ, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, j)) =
      1 / |z (0, 0)| ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  change (∑' j : ℕ, dualCoord p (k + 1, j)) = 1 / |z (0, 0)| ^ (k + 1)
  have hz1 : 1 < |z (0, 0)| := one_lt_abs_first_coord_of_related hrel
  have hineq := candidate_scalar_ineq_aux hrel hz1
  rw [sub_self, zero_mul] at hineq
  have hsumm := summable_candidate_series p hz1
  have hterm_zero : (4 : ℝ)⁻¹ ^ (k + 1) *
      ((∑' j : ℕ, dualCoord p (k + 1, j)) - 1 / |z (0, 0)| ^ (k + 1)) ^ 2 = 0 :=
    le_antisymm ((hsumm.le_tsum k (fun _ _ ↦ by positivity)).trans hineq) (by positivity)
  have h4ne : (4 : ℝ)⁻¹ ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rcases mul_eq_zero.1 hterm_zero with hzero | hsq
  · exact absurd hzero h4ne
  · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)

/-- Recovered leading coordinate `\eqref{eq:recoveredscalar}`:
$p_{0,0} = z_{0,0} - \mathrm{sgn}(z_{0,0})$. -/
theorem pCoord_zero_zero_eq {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (0, 0) =
      z (0, 0) - (SignType.sign (z (0, 0)) : ℝ) := by
  change dualCoord p (0, 0) = z (0, 0) - (SignType.sign (z (0, 0)) : ℝ)
  have hz1 : 1 < |z (0, 0)| := one_lt_abs_first_coord_of_related hrel
  let δ₀ : ℝ := (|z (0, 0)| - 1) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.2 hz1)
  let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos hδ₀_pos (by positivity)
  have hδ_lt (n : ℕ) : δ n < |z (0, 0)| - 1 := by
    have hle : δ n ≤ δ₀ :=
      div_le_self hδ₀_pos.le (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    dsimp only [δ₀] at hle
    linarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have heq : δ = fun n : ℕ ↦ δ₀ * (1 / ((n : ℝ) + 1)) := by
      funext n
      dsimp only [δ]
      ring
    rw [heq]
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsign_shift (w : ℝ) (hw : |w - z (0, 0)| < |z (0, 0)| - 1) :
      SignType.sign w = SignType.sign (z (0, 0)) := by
    rcases lt_trichotomy (z (0, 0)) 0 with hzneg | hz0 | hzpos
    · rw [abs_of_neg hzneg] at hz1 hw
      have hw_lt : w < -1 := by linarith [(abs_lt.1 hw).2]
      rw [sign_neg (by linarith), sign_neg hzneg]
    · rw [hz0, abs_zero] at hz1
      linarith
    · rw [abs_of_pos hzpos] at hz1 hw
      have hw_gt : 1 < w := by linarith [(abs_lt.1 hw).1]
      rw [sign_pos (by linarith), sign_pos hzpos]
  have hpos_dir (n : ℕ) : 0 ≤ dualCoord p (0, 0) - (z (0, 0) - δ n) +
      (SignType.sign (z (0, 0)) : ℝ) := by
    let t : ℝ := z (0, 0) - δ n
    have ht_dist : |t - z (0, 0)| < |z (0, 0)| - 1 := by
      have hsub : t - z (0, 0) = -δ n := by dsimp only [t]; ring
      rw [hsub, abs_neg, abs_of_pos (hδ_pos n)]
      exact hδ_lt n
    have ht1 : 1 < |t| := by
      have htri : |z (0, 0)| ≤ |t| + |z (0, 0) - t| := by
        simpa only [add_sub_cancel] using abs_add_le t (z (0, 0) - t)
      have hcomm : |z (0, 0) - t| = |t - z (0, 0)| := abs_sub_comm _ _
      linarith
    have hlineq := candidate_scalar_ineq_aux hrel ht1
    have hnonneg : 0 ≤ ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    have hprod_nn : 0 ≤ δ n * (dualCoord p (0, 0) - t + (SignType.sign (z (0, 0)) : ℝ)) := by
      have hzt : z (0, 0) - t = δ n := by dsimp only [t]; ring
      rw [hzt, hsign_shift t ht_dist] at hlineq
      linarith
    exact (mul_nonneg_iff_of_pos_left (hδ_pos n)).1 hprod_nn
  have hneg_dir (n : ℕ) : dualCoord p (0, 0) - (z (0, 0) + δ n) +
      (SignType.sign (z (0, 0)) : ℝ) ≤ 0 := by
    let t : ℝ := z (0, 0) + δ n
    have ht_dist : |t - z (0, 0)| < |z (0, 0)| - 1 := by
      have hsub : t - z (0, 0) = δ n := by dsimp only [t]; ring
      rw [hsub, abs_of_pos (hδ_pos n)]
      exact hδ_lt n
    have ht1 : 1 < |t| := by
      have htri : |z (0, 0)| ≤ |t| + |z (0, 0) - t| := by
        simpa only [add_sub_cancel] using abs_add_le t (z (0, 0) - t)
      have hcomm : |z (0, 0) - t| = |t - z (0, 0)| := abs_sub_comm _ _
      linarith
    have hlineq := candidate_scalar_ineq_aux hrel ht1
    have hnonneg : 0 ≤ ∑' b : ℕ, (4 : ℝ)⁻¹ ^ (b + 1) *
        ((∑' j : ℕ, dualCoord p (b + 1, j)) - 1 / |t| ^ (b + 1)) ^ 2 :=
      tsum_nonneg fun _ ↦ by positivity
    have hprod_nn : 0 ≤ (-δ n) * (dualCoord p (0, 0) - t + (SignType.sign (z (0, 0)) : ℝ)) := by
      have hzt : z (0, 0) - t = -δ n := by dsimp only [t]; ring
      rw [hzt, hsign_shift t ht_dist] at hlineq
      linarith
    by_contra hgt
    push Not at hgt
    have hpos_mul : 0 < δ n * (dualCoord p (0, 0) - t + (SignType.sign (z (0, 0)) : ℝ)) :=
      mul_pos (hδ_pos n) hgt
    linarith
  have hlower : z (0, 0) - (SignType.sign (z (0, 0)) : ℝ) ≤ dualCoord p (0, 0) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ dualCoord p (0, 0) - (z (0, 0) - δ n) + (SignType.sign (z (0, 0)) : ℝ))
        atTop (𝓝 (dualCoord p (0, 0) - (z (0, 0) - 0) + (SignType.sign (z (0, 0)) : ℝ))) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.sub hδ_tendsto)).add tendsto_const_nhds)
    have hge := ge_of_tendsto hlim (Eventually.of_forall hpos_dir)
    linarith
  have hupper : dualCoord p (0, 0) ≤ z (0, 0) - (SignType.sign (z (0, 0)) : ℝ) := by
    have hlim : Tendsto
        (fun n : ℕ ↦ dualCoord p (0, 0) - (z (0, 0) + δ n) + (SignType.sign (z (0, 0)) : ℝ))
        atTop (𝓝 (dualCoord p (0, 0) - (z (0, 0) + 0) + (SignType.sign (z (0, 0)) : ℝ))) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.add hδ_tendsto)).add tendsto_const_nhds)
    have hle := le_of_tendsto hlim (Eventually.of_forall hneg_dir)
    linarith
  linarith

/-- Full coordinate recovery `\eqref{eq:recoveredformula}`: if $(z, p)$ is monotonically related to
$\mathrm{gra}(A)$, then $p_i = (Az)_i$ for every $i \in I$. -/
theorem pCoord_eq_botCoord {z : SpaceX} {p : StrongDual ℝ SpaceX}
    (hrel : MonotoneOperator.IsDualMonotonicallyRelated botOperator z p) (i : Index) :
    (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i = botCoord z i := by
  rcases i with ⟨b, j⟩
  by_cases hb : b = 0
  · subst b
    by_cases hj : j = 0
    · subst j
      rw [pCoord_zero_zero_eq hrel, botCoord_zero_zero]
    · rw [pCoord_zero_of_ne_zero hrel hj, botCoord_zero_of_ne_zero z hj]
  · induction j with
    | zero =>
      have htail := z_eq_tail_pCoord hrel hb 0
      have hsum := tsum_pCoord_block hrel hb
      have hsplit : (∑' k : ℕ, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, k)) =
          (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0) +
            ∑' m : ℕ, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0 + 1 + m) := by
        have h0 := (summable_dualCoord_block p b).tsum_eq_zero_add
        change _ = dualCoord p (b, 0) + ∑' m : ℕ, dualCoord p (b, m + 1) at h0
        have hshift : (∑' m : ℕ, dualCoord p (b, m + 1)) =
            ∑' m : ℕ, dualCoord p (b, 0 + 1 + m) := by
          refine tsum_congr fun m ↦ ?_
          refine congrArg (dualCoord p) (Prod.ext rfl (by omega))
        exact h0.trans (congrArg (dualCoord p (b, 0) + ·) hshift)
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ b := pow_pos (by norm_num) b
      have hmul : (4 : ℝ) ^ b * z (b, 0) =
          -((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0) +
            2 * ∑' m : ℕ, (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0 + 1 + m)) := by
        have h1 : (4 : ℝ) ^ b * z (b, 0) = (4 : ℝ) ^ b * (-((4 : ℝ)⁻¹ ^ b) *
            ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0) +
              2 * ∑' m : ℕ,
                (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0 + 1 + m))) :=
          congrArg ((4 : ℝ) ^ b * ·) htail
        rw [inv_pow] at h1
        have h2 : (4 : ℝ) ^ b * (-((4 : ℝ) ^ b)⁻¹ *
            ((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0) +
              2 * ∑' m : ℕ,
                (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0 + 1 + m))) =
            -((ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0) +
              2 * ∑' m : ℕ,
                (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p (b, 0 + 1 + m)) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ h4pos.ne', one_mul]
        exact h1.trans h2
      rw [botCoord_block_zero z hb]
      have hdiv : (2 : ℝ) / |z (0, 0)| ^ b = 2 * (1 / |z (0, 0)| ^ b) := by ring
      linarith
    | succ j ih =>
      have hp_rec := pCoord_add_succ hrel hb j
      have hz_rec := botCoord_add_succ z hb j
      linarith

/-- The explicit operator $A : c_0(I) \rightrightarrows \ell^1(I)$ is maximally monotone
(`Section 5`). -/
theorem botOperator_isDualMaximalMonotone :
    MonotoneOperator.IsMaximalDualMonotone botOperator := by
  rw [MonotoneOperator.isMaximalDualMonotone_iff_forall_mem]
  refine ⟨botOperator_isDualMonotone, fun z p hrel ↦ ?_⟩
  have hz1 : 1 < |z (0, 0)| := one_lt_abs_first_coord_of_related hrel
  have hsumm : Summable (botCoord z) := by
    have hp_sum :
        Summable (fun i : Index ↦ (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm p i) :=
      summable_abs_iff.1 (summable_abs_dualCoord p)
    exact hp_sum.congr (pCoord_eq_botCoord hrel)
  have hz : z ∈ botDomain := mem_botDomain_iff.2 ⟨hz1, hsumm⟩
  refine mem_botOperator_iff.2 ⟨hz, ?_⟩
  apply (ZeroAtInftyContinuousMap.dualEquiv ℝ Index).symm.injective
  rw [dualEquiv_symm_botFunctional]
  ext i
  rw [botL1_apply]
  exact pCoord_eq_botCoord hrel i

end Papers.arxiv_2609_13906
