module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01494.QuditResonatorOps

/-!
# Qudit-Resonator TEBD Drift Sectors, Rank-1 Control MPOs, and 11-Site CNOT Circuit

This module formalizes the three-sector TEBD factorization, exact rank-1 control MPO sandwich,
energy-level observables, and simultaneous 11-site `CNOT` target transformations for the
multi-level qudit-resonator chain benchmark from DelMastro, Appelö, and Cheng, *Completely Positive
and Trace Preserving Schemes with Tensor Train Compression for the Lindblad Equation*
(`arXiv:2605.01494v1`, Section 6.3 and Appendix E), under standard Lean axioms.

## Main declarations

* Three-sector TEBD drift factorization: `quditResDriftSector1`, `quditResDriftSector2`,
  `commute_quditResDriftSector1_term`, `commute_quditResDriftSector2_term`,
  `schrodingerFlow_quditResDriftSector1`, `schrodingerFlow_quditResDriftSector2`, `tripleEdges`,
  `quditResChainEdges`, `quditResDriftSector1Paper`, `quditResDriftSector2Paper`,
  `quditResMidSelfKerrBlock`, `quditResDriftSector1Repaired`, `quditResDriftSector2Repaired`,
  `commute_quditResDriftSector1Repaired_term`, `commute_quditResDriftSector2Repaired_term`,
  `schrodingerFlow_quditResDriftSector1Repaired`, `schrodingerFlow_quditResDriftSector2Repaired`,
  `quditResDriftSector1Repaired_add_sector2Repaired_eq`,
  `quditResChain_nestedStrang_error_le`,
  `quditResDriftSector1Paper_add_sector2Paper_ne_deviceHamiltonian`.
* Exact rank-1 control propagator MPO (on `TensorTrain.TTOperator`): `controlFlowMPO`,
  `eval_controlFlowMPO`, `eval_controlFlowMPO_sandwich`.
* Observables and 11-site `CNOT` circuit witnesses: `expectedEnergyLevel`,
  `expectedEnergyLevel_pure_basis`, `quditResCNOT`, `quditResCNOTRev`,
  `card_multiIndex_quditResChainDims`, `quditResInitState`, `quditResTargetState`,
  `quditResChain_cnot_target`, `quditResCNOTMatrix`, `quditResCNOTRevMatrix`, `quditResInitBasis`,
  `quditResTargetBasis`, `quditResChain_cnot_mulVec`.

## Source correspondence

* Section 6.3 (`main.tex`, lines 1040–1217, Eqs. (6.16)–(6.19)) & Appendix E (`supplement.tex`,
  lines 253–260, 289–312, Eqs. (E.5)–(E.8), (E.10)–(E.14)): `quditResDriftSector1`,
  `quditResDriftSector2`, `quditResDriftSector1Paper`, `quditResDriftSector2Paper`,
  `quditResDriftSector1Repaired`, `quditResDriftSector2Repaired`,
  `schrodingerFlow_quditResDriftSector1`, `schrodingerFlow_quditResDriftSector2`,
  `schrodingerFlow_quditResDriftSector1Repaired`, `schrodingerFlow_quditResDriftSector2Repaired`,
  `quditResDriftSector1Repaired_add_sector2Repaired_eq`,
  `quditResChain_nestedStrang_error_le`,
  `quditResDriftSector1Paper_add_sector2Paper_ne_deviceHamiltonian`, `controlFlowMPO`,
  `eval_controlFlowMPO`, `eval_controlFlowMPO_sandwich`, `expectedEnergyLevel`, `quditResCNOT`,
  `quditResCNOTRev`, `quditResCNOTMatrix`, `quditResCNOTRevMatrix`, `quditResInitState`,
  `quditResTargetState`, `quditResInitBasis`, `quditResTargetBasis`, `quditResChain_cnot_target`,
  `quditResChain_cnot_mulVec`.

## Formalization Notes

See `README.md#formalization-notes` §4 for Appendix E, Eqs. (E.5)–(E.7) (`supplement.tex`,
lines 254–259, missing middle-resonator self-Kerr terms in the even-parity triples, repaired by
`quditResDriftSector1Repaired` and `quditResDriftSector2Repaired`). Also note that `main.tex` line
1197 mentions $T_{\mathrm{gate}} = 500$ ns whereas line 1115 and Figure 8 caption (`main.tex`,
line 1172) specify $550$ ns.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder
open TensorTrain (TTOperator)
open QuantumInformation (bosonAnnihilate bosonNumber_apply bosonSelfKerr_apply)

namespace Papers.arxiv_2605_01494

noncomputable section

section QuditResonatorTEBD

/-- Even-indexed three-site cross-Kerr drift sector
`H_1 = ∑_{r even, 2r + 2 < d} H_{CK}^{(r)}` (`r < (d - 1) / 2 ↔ 2 * r + 2 < d`). -/
def quditResDriftSector1 {d : ℕ} (n : Fin d → ℕ) (ξCross : Fin d → Fin d → ℝ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ r : Fin ((d - 1) / 2),
    if r.1 % 2 = 0 then quditResCrossKerrBlock n r.1 (by omega) ξCross else 0

/-- Odd-indexed three-site self-Kerr plus cross-Kerr drift sector
`H_2 = ∑_{r odd, 2r + 2 < d} (H_{SK}^{(r)} + H_{CK}^{(r)})`. -/
def quditResDriftSector2 {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ r : Fin ((d - 1) / 2),
    if r.1 % 2 = 1 then
      quditResSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0

/-- Pairwise commutativity of the summands in `quditResDriftSector1`. -/
theorem commute_quditResDriftSector1_term {d : ℕ} (n : Fin d → ℕ) (ξCross : Fin d → Fin d → ℝ)
    (r r' : Fin ((d - 1) / 2)) :
    Commute (if r.1 % 2 = 0 then quditResCrossKerrBlock n r.1 (by omega) ξCross else 0)
      (if r'.1 % 2 = 0 then quditResCrossKerrBlock n r'.1 (by omega) ξCross else 0) := by
  split_ifs with hr hr'
  · rcases lt_trichotomy r.1 r'.1 with hlt | heq | hgt
    · exact commute_quditResCrossKerrBlock_of_dist n (by omega) (by omega)
        (Or.inl (by omega)) ξCross
    · rw [Fin.ext heq]
    · exact commute_quditResCrossKerrBlock_of_dist n (by omega) (by omega)
        (Or.inr (by omega)) ξCross
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Pairwise commutativity of the summands in `quditResDriftSector2`. -/
theorem commute_quditResDriftSector2_term {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) (r r' : Fin ((d - 1) / 2)) :
    Commute
      (if r.1 % 2 = 1 then
        quditResSelfKerrBlock n r.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r.1 (by omega) ξCross
      else 0)
      (if r'.1 % 2 = 1 then
        quditResSelfKerrBlock n r'.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r'.1 (by omega) ξCross
      else 0) := by
  split_ifs with hr hr'
  · rcases lt_trichotomy r.1 r'.1 with hlt | heq | hgt
    · exact commute_quditResSelfKerr_add_crossKerr_of_dist n (by omega) (by omega)
        (Or.inl (by omega)) ξSelf ξCross
    · rw [Fin.ext heq]
    · exact commute_quditResSelfKerr_add_crossKerr_of_dist n (by omega) (by omega)
        (Or.inr (by omega)) ξSelf ξCross
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Exact product-exponential factorization of the even-indexed cross-Kerr drift sector `H_1`. -/
theorem schrodingerFlow_quditResDriftSector1 {d : ℕ} (n : Fin d → ℕ) (h : ℝ)
    (ξCross : Fin d → Fin d → ℝ) :
    schrodingerFlow h (quditResDriftSector1 n ξCross) =
      (List.ofFn fun r : Fin ((d - 1) / 2) ↦
        if r.1 % 2 = 0 then
          schrodingerFlow h (quditResCrossKerrBlock n r.1 (by omega) ξCross)
        else 1).prod := by
  let Hsub : Fin ((d - 1) / 2) → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun r ↦ if r.1 % 2 = 0 then quditResCrossKerrBlock n r.1 (by omega) ξCross else 0
  change schrodingerFlow h (∑ r : Fin ((d - 1) / 2), Hsub r) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub
    (commute_quditResDriftSector1_term n ξCross)]
  congr 2; funext r; dsimp only [Hsub]; split_ifs
  · rfl
  · exact schrodingerFlow_zero_right h

/-- Exact product-exponential factorization of the odd-indexed self-Kerr plus cross-Kerr drift
sector `H_2`. -/
theorem schrodingerFlow_quditResDriftSector2 {d : ℕ} (n : Fin d → ℕ) (h : ℝ)
    (ξSelf : Fin d → ℝ) (ξCross : Fin d → Fin d → ℝ) :
    schrodingerFlow h (quditResDriftSector2 n ξSelf ξCross) =
      (List.ofFn fun r : Fin ((d - 1) / 2) ↦
        if r.1 % 2 = 1 then
          schrodingerFlow h (quditResSelfKerrBlock n r.1 (by omega) ξSelf +
            quditResCrossKerrBlock n r.1 (by omega) ξCross)
        else 1).prod := by
  let Hsub : Fin ((d - 1) / 2) → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun r ↦ if r.1 % 2 = 1 then
      quditResSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0
  change schrodingerFlow h (∑ r : Fin ((d - 1) / 2), Hsub r) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub
    (commute_quditResDriftSector2_term n ξSelf ξCross)]
  congr 2; funext r; dsimp only [Hsub]; split_ifs
  · rfl
  · exact schrodingerFlow_zero_right h

/-- Rank-1 MPO representation of the control propagator
`exp(-i * h * H_c) = ⊗_q exp(-i * h * (ctrl q • A_q + conj(ctrl q) • A_qᴴ))`
with unit bond dimensions `fun _ ↦ 1` using canonical `TensorTrain.TTOperator`. -/
def controlFlowMPO {d : ℕ} (n : Fin d → ℕ) (h : ℝ) (ctrl : Fin d → ℂ) :
    TTOperator d n n (fun _ ↦ 1) ℂ :=
  ttOperatorOfSiteOps fun q ↦
    schrodingerFlow h
      (ctrl q • bosonAnnihilate (n q) + star (ctrl q) • (bosonAnnihilate (n q))ᴴ)

private lemma matrix_schrodingerFlow_singleSite {d : ℕ} (n : Fin d → ℕ) (q : Fin d) (h : ℝ)
    (C : Matrix (Fin (n q)) (Fin (n q)) ℂ) :
    schrodingerFlow h (singleSiteMatrix n q C) = singleSiteMatrix n q (schrodingerFlow h C) := by
  open scoped Matrix.Norms.Operator in
  let Φ : Matrix (Fin (n q)) (Fin (n q)) ℂ →ₗ[ℂ]
      Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    { toFun := singleSiteMatrix n q
      map_add' := fun A B ↦ by
        ext i j; simp only [singleSiteMatrix_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun c A ↦ by
        ext i j
        simp only [singleSiteMatrix_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  have hΦ_apply (X : Matrix (Fin (n q)) (Fin (n q)) ℂ) : Φ X = singleSiteMatrix n q X := rfl
  have hcont : Continuous Φ := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases hcond : ∀ r ≠ q, i r = j r
    · exact (continuous_apply_apply (i q) (j q)).congr
        fun (X : Matrix (Fin (n q)) (Fin (n q)) ℂ) ↦ by
          change X (i q) (j q) = singleSiteMatrix n q X i j
          rw [singleSiteMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond)]
    · exact continuous_const.congr fun (X : Matrix (Fin (n q)) (Fin (n q)) ℂ) ↦ by
        change (0 : ℂ) = singleSiteMatrix n q X i j
        rw [singleSiteMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ False.elim (hcond hp)]
  have hpow : ∀ (X : Matrix (Fin (n q)) (Fin (n q)) ℂ) (m : ℕ), Φ X ^ m = Φ (X ^ m) := by
    intro X m
    induction m with
    | zero =>
      ext i j; simp only [pow_zero, hΦ_apply, singleSiteMatrix_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        split_ifs with hcond hq
        · exfalso
          refine hij (funext fun r ↦ ?_)
          by_cases hr : r = q
          · exact hr ▸ hq
          · exact hcond r hr
        · rfl
        · rfl
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, hΦ_apply, hΦ_apply, hΦ_apply,
        ← singleSiteMatrix_mul_same n q (X ^ m) X]
  let S := (-Complex.I * (h : ℂ)) • C
  let L := ContinuousLinearMap.mk Φ hcont
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Φ S)
  have h2 : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • (Φ S ^ m)) (Φ (NormedSpace.exp S)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL L).congr_fun fun m ↦ by
      change ((m.factorial : ℂ)⁻¹) • (Φ S ^ m) = Φ (((m.factorial : ℂ)⁻¹) • S ^ m)
      rw [Φ.map_smul ((m.factorial : ℂ)⁻¹) (S ^ m)]
      exact congr_arg (((m.factorial : ℂ)⁻¹) • ·) (hpow S m)
  change NormedSpace.exp ((-Complex.I * (h : ℂ)) • Φ C) = Φ (NormedSpace.exp S)
  rw [← Φ.map_smul]; exact h1.unique h2

/-- Exact evaluation of the rank-1 control MPO `controlFlowMPO n h ctrl` equals
`schrodingerFlow h (quditResControlHamiltonian n ctrl)` without any MPO truncation. -/
theorem eval_controlFlowMPO {d : ℕ} (n : Fin d → ℕ) (h : ℝ) (ctrl : Fin d → ℂ) :
    (controlFlowMPO n h ctrl).eval = schrodingerFlow h (quditResControlHamiltonian n ctrl) := by
  let Hq : Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun q ↦
    ctrl q • siteLoweringOp n q + star (ctrl q) • (siteLoweringOp n q)ᴴ
  have hcomm : ∀ p q : Fin d, Commute (Hq p) (Hq q) := fun p q ↦ by
    by_cases hpq : p = q
    · rw [hpq]
    · simp only [Hq, siteLoweringOp_def, singleSiteMatrix_conjTranspose]
      have hadd (A : Matrix (Fin (n p)) (Fin (n p)) ℂ) :
          ctrl p • singleSiteMatrix n p A + star (ctrl p) • singleSiteMatrix n p Aᴴ =
            singleSiteMatrix n p (ctrl p • A + star (ctrl p) • Aᴴ) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, singleSiteMatrix_apply, smul_eq_mul]
        split_ifs <;> ring
      have hadd' (B : Matrix (Fin (n q)) (Fin (n q)) ℂ) :
          ctrl q • singleSiteMatrix n q B + star (ctrl q) • singleSiteMatrix n q Bᴴ =
            singleSiteMatrix n q (ctrl q • B + star (ctrl q) • Bᴴ) := by
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, singleSiteMatrix_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hadd, hadd']
      exact commute_singleSiteMatrix_of_ne n hpq _ _
  have hsum : quditResControlHamiltonian n ctrl = ∑ q : Fin d, Hq q :=
    quditResControlHamiltonian_def n ctrl
  rw [hsum, matrix_schrodingerFlow_sum_fin_of_commute h Hq hcomm]
  have hprod : (List.ofFn fun q : Fin d ↦ schrodingerFlow h (Hq q)).prod =
      (controlFlowMPO n h ctrl).eval := by
    have hfactor : ∀ q : Fin d, schrodingerFlow h (Hq q) =
        singleSiteMatrix n q
          (schrodingerFlow h (ctrl q • bosonAnnihilate (n q) +
            star (ctrl q) • (bosonAnnihilate (n q))ᴴ)) := fun q ↦ by
      have hHq : Hq q = singleSiteMatrix n q
          (ctrl q • bosonAnnihilate (n q) + star (ctrl q) • (bosonAnnihilate (n q))ᴴ) := by
        ext i j
        simp only [Hq, siteLoweringOp_def, singleSiteMatrix_conjTranspose, Matrix.add_apply,
          Matrix.smul_apply, singleSiteMatrix_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [hHq, matrix_schrodingerFlow_singleSite]
    simp_rw [hfactor]
    have hsingle_prod : ∀ (L : List (Fin d)) (_hl : L.Nodup)
        (ops : (q : Fin d) → Matrix (Fin (n q)) (Fin (n q)) ℂ) (i j : MultiIndex n),
        ((L.map fun q ↦ singleSiteMatrix n q (ops q)).prod) i j =
          if ∀ q ∉ L, i q = j q then ∏ q ∈ L.toFinset, ops q (i q) (j q) else 0 := by
      intro L hl ops
      induction L with
      | nil =>
        intro i j
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil,
          not_false_eq_true, forall_true_left, List.toFinset_nil, Finset.prod_empty]
        by_cases hij : i = j
        · subst hij; simp
        · have : ¬ (∀ q, i q = j q) := fun h ↦ hij (funext h)
          simp [hij, this]
      | cons q₀ rest ih =>
        intro i j
        have hnodup : rest.Nodup := (List.nodup_cons.mp hl).2
        have hnotin : q₀ ∉ rest := (List.nodup_cons.mp hl).1
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
        let mid : MultiIndex n := Function.update i q₀ (j q₀)
        by_cases hrest_out : ∀ q ∉ (q₀ :: rest), i q = j q
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hrest_out),
            List.toFinset_cons, Finset.prod_insert (List.mem_toFinset.not.mpr hnotin)]
          rw [Finset.sum_eq_single mid]
          · have h1 : ∀ r ≠ q₀, i r = mid r := fun r hr ↦ by simp [mid, hr]
            have h2 : ∀ r ∉ rest, mid r = j r := fun r hr ↦ by
              by_cases hrq : r = q₀
              · subst hrq; simp [mid]
              · have hmem : r ∉ (q₀ :: rest) := by simp [hrq, hr]
                simpa only [mid, Function.update_of_ne hrq] using hrest_out r hmem
            rw [singleSiteMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
              ih hnodup mid j, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h2)]
            simp only [mid, Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun r hr ↦ ?_
            have hrq : r ≠ q₀ := fun h ↦ hnotin (h ▸ List.mem_toFinset.mp hr)
            simp [hrq]
          · intro m _ hm
            by_cases h1 : ∀ r ≠ q₀, i r = m r
            · have hnot2 : ¬ (∀ r ∉ rest, m r = j r) := by
                intro h2
                refine hm (funext fun r ↦ ?_)
                by_cases hrq : r = q₀
                · subst hrq; exact (h2 r hnotin).trans (by simp [mid])
                · simpa only [mid, Function.update_of_ne hrq] using (h1 r hrq).symm
              rw [ih hnodup m j, ite_eq_right_iff.mpr fun hp ↦ False.elim (hnot2 hp), mul_zero]
            · rw [singleSiteMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp),
                zero_mul]
          · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hrest_out hp)]
          push Not at hrest_out
          obtain ⟨q, hqnot, hijq⟩ := hrest_out
          have hq0 : q ≠ q₀ := fun h ↦ hqnot (by simp [h])
          have hqr : q ∉ rest := fun h ↦ hqnot (by simp [h])
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases h1 : ∀ r ≠ q₀, i r = m r
          · have hnot2 : ¬ (∀ r ∉ rest, m r = j r) := fun h2 ↦
              hijq ((h1 q hq0).trans (h2 q hqr))
            rw [ih hnodup m j, ite_eq_right_iff.mpr fun hp ↦ False.elim (hnot2 hp), mul_zero]
          · rw [singleSiteMatrix_apply, ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp),
              zero_mul]
    ext i j
    have hL : (List.finRange d).Nodup := List.nodup_finRange d
    have hmap : (List.ofFn fun q : Fin d ↦ singleSiteMatrix n q
          (schrodingerFlow h (ctrl q • bosonAnnihilate (n q) +
            star (ctrl q) • (bosonAnnihilate (n q))ᴴ))) =
        (List.finRange d).map fun q ↦ singleSiteMatrix n q
          (schrodingerFlow h (ctrl q • bosonAnnihilate (n q) +
            star (ctrl q) • (bosonAnnihilate (n q))ᴴ)) :=
      List.ofFn_eq_map
    have hvac : ∀ q : Fin d, q ∉ List.finRange d → i q = j q :=
      fun q hq ↦ False.elim (hq (List.mem_finRange q))
    rw [hmap, hsingle_prod (List.finRange d) hL _ i j,
      ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hvac)),
      controlFlowMPO, eval_ttOperatorOfSiteOps]
    exact Finset.prod_congr (by ext q; simp) fun q _ ↦ rfl
  exact hprod.symm

/-- Exact control–device–control sandwich: composing rank-1 `controlFlowMPO n (h / 2) ctrl` on left
and right of any device `TensorTrain.TTOperator` `Ud` evaluates to
`U_c(h/2) * Ud * U_c(h/2)`. -/
theorem eval_controlFlowMPO_sandwich {d : ℕ} (n : Fin d → ℕ) (h : ℝ) (ctrl : Fin d → ℂ)
    {b : Fin (d + 1) → ℕ} [NeZero (b 0)] [NeZero (b (Fin.last d))]
    (Ud : TTOperator d n n b ℂ) :
    Matrix.of (((controlFlowMPO n (h / 2) ctrl).comp Ud).comp
        (controlFlowMPO n (h / 2) ctrl)).eval =
      schrodingerFlow (h / 2) (quditResControlHamiltonian n ctrl) *
        Matrix.of Ud.eval * schrodingerFlow (h / 2) (quditResControlHamiltonian n ctrl) := by
  have : NeZero ((fun k : Fin (d + 1) ↦ 1 * b k) 0) :=
    ⟨Nat.mul_ne_zero one_ne_zero (NeZero.ne (b 0))⟩
  have : NeZero ((fun k : Fin (d + 1) ↦ 1 * b k) (Fin.last d)) :=
    ⟨Nat.mul_ne_zero one_ne_zero (NeZero.ne (b (Fin.last d)))⟩
  rw [ttOperator_eval_comp_matrix, ttOperator_eval_comp_matrix,
    congr_arg Matrix.of (eval_controlFlowMPO n (h / 2) ctrl)]
  rfl

/-- Cross-Kerr coupling edge triple `[(2r, 2r+1), (2r+1, 2r+2), (2r, 2r+2)]` around resonator
`2r + 1`. -/
def tripleEdges {d : ℕ} (r : ℕ) (hr : 2 * r + 2 < d) : List (Fin d × Fin d) :=
  [(⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩),
   (⟨2 * r + 1, by omega⟩, ⟨2 * r + 2, hr⟩),
   (⟨2 * r, by omega⟩, ⟨2 * r + 2, hr⟩)]

/-- Prefix edge builder for the first `m` three-site qudit-resonator triples. -/
def quditResChainEdgesAux (d : ℕ) : ℕ → List (Fin d × Fin d)
  | 0 => []
  | m + 1 =>
    quditResChainEdgesAux d m ++ if h : 2 * m + 2 < d then tripleEdges m h else []

/-- Full cross-Kerr coupling edge list of a `d`-site alternating qudit-resonator chain (`(d - 1) /
2` three-site triples, covering all 15 couplings at `d = 11`). -/
def quditResChainEdges (d : ℕ) : List (Fin d × Fin d) :=
  quditResChainEdgesAux d ((d - 1) / 2)

/-- Literal 1-based parity Sector 1 `H_1` from Eq. (E.6) (`r_1based = r + 1` even, i.e., `r.1 % 2
= 1`): sum of three-site cross-Kerr blocks `H_{CK}` over odd 0-based `r` (`r = 1, 3` at `d = 11`).
-/
def quditResDriftSector1Paper {d : ℕ} (n : Fin d → ℕ) (ξCross : Fin d → Fin d → ℝ) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ r : Fin ((d - 1) / 2),
    if r.1 % 2 = 1 then quditResCrossKerrBlock n r.1 (by omega) ξCross else 0

/-- Literal 1-based parity Sector 2 `H_2` from Eq. (E.7) (`r_1based = r + 1` odd, i.e., `r.1 % 2
= 0`): sum of `H_{SK} + H_{CK}` over even 0-based `r` (`r = 0, 2, 4` at `d = 11`). -/
def quditResDriftSector2Paper {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ r : Fin ((d - 1) / 2),
    if r.1 % 2 = 0 then
      quditResSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0

/-- Single middle-resonator self-Kerr operator `-(ξ_{2r+1}/2) (a_{2r+1}†)^2 a_{2r+1}^2` on site
`2r + 1` of triple `r`. -/
def quditResMidSelfKerrBlock {d : ℕ} (n : Fin d → ℕ) (r : ℕ) (hr : 2 * r + 2 < d)
    (ξSelf : Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  let qR : Fin d := ⟨2 * r + 1, by omega⟩
  (-(((ξSelf qR / 2 : ℝ) : ℂ) • (((siteLoweringOp n qR)ᴴ) ^ 2 * (siteLoweringOp n qR) ^ 2)))

/-- Repaired Sector 1 adding `quditResMidSelfKerrBlock` at even 1-based triples (`r.1 % 2 = 1`)
so that the missing resonator self-Kerr terms are included while preserving pairwise triple
disjointness. -/
def quditResDriftSector1Repaired {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ r : Fin ((d - 1) / 2),
    if r.1 % 2 = 1 then
      quditResMidSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0

/-- Repaired Sector 2 (`quditResDriftSector2Paper`, odd 1-based triples `r.1 % 2 = 0`). -/
def quditResDriftSector2Repaired {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  quditResDriftSector2Paper n ξSelf ξCross

private lemma commute_siteOp_of_val_ne {d : ℕ} (n : Fin d → ℕ) {p q : Fin d}
    (hpq : p.1 ≠ q.1) (A : Matrix (Fin (n p)) (Fin (n p)) ℂ)
    (B : Matrix (Fin (n q)) (Fin (n q)) ℂ) :
    Commute (singleSiteMatrix n p A) (singleSiteMatrix n q B) :=
  commute_singleSiteMatrix_of_ne n (fun h ↦ hpq (congr_arg Fin.val h)) A B

private lemma siteKerr_eq_singleSite {d : ℕ} (n : Fin d → ℕ) (p : Fin d) :
    ((siteLoweringOp n p)ᴴ) ^ 2 * (siteLoweringOp n p) ^ 2 =
      singleSiteMatrix n p (((bosonAnnihilate (n p))ᴴ) ^ 2 * (bosonAnnihilate (n p)) ^ 2) := by
  rw [siteLoweringOp_def, singleSiteMatrix_conjTranspose, sq, sq, sq, sq,
    singleSiteMatrix_mul_same, singleSiteMatrix_mul_same, singleSiteMatrix_mul_same]

private lemma siteNum_eq_singleSite {d : ℕ} (n : Fin d → ℕ) (p : Fin d) :
    (siteLoweringOp n p)ᴴ * siteLoweringOp n p =
      singleSiteMatrix n p ((bosonAnnihilate (n p))ᴴ * bosonAnnihilate (n p)) := by
  rw [siteLoweringOp_def, singleSiteMatrix_conjTranspose, ← singleSiteMatrix_mul_same]

/-- Pairwise commutativity of the summands in `quditResDriftSector1Repaired`. -/
theorem commute_quditResDriftSector1Repaired_term {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) (r r' : Fin ((d - 1) / 2)) :
    Commute
      (if r.1 % 2 = 1 then
        quditResMidSelfKerrBlock n r.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r.1 (by omega) ξCross
      else 0)
      (if r'.1 % 2 = 1 then
        quditResMidSelfKerrBlock n r'.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r'.1 (by omega) ξCross
      else 0) := by
  have hmid_comm : ∀ {a b : ℕ} (ha : 2 * a + 2 < d) (hb : 2 * b + 2 < d), a + 1 < b →
      Commute (quditResMidSelfKerrBlock n a ha ξSelf) (quditResMidSelfKerrBlock n b hb ξSelf) := by
    intro a b ha hb hlt
    simp only [quditResMidSelfKerrBlock, siteKerr_eq_singleSite]
    exact (((commute_siteOp_of_val_ne n (by dsimp; omega) _ _).smul_left _).neg_left.smul_right
      _).neg_right
  have hmid_ck : ∀ {a b : ℕ} (ha : 2 * a + 2 < d) (hb : 2 * b + 2 < d),
      a + 1 < b ∨ b + 1 < a →
      Commute (quditResMidSelfKerrBlock n a ha ξSelf) (quditResCrossKerrBlock n b hb ξCross) := by
    intro a b ha hb hdisj
    have hnum_comm : ∀ {x y : Fin d}, (2 * a + 1) ≠ x.1 → (2 * a + 1) ≠ y.1 →
        Commute (quditResMidSelfKerrBlock n a ha ξSelf)
          (((siteLoweringOp n x)ᴴ * siteLoweringOp n x) *
            ((siteLoweringOp n y)ᴴ * siteLoweringOp n y)) := fun {x y} hx hy ↦ by
      simp only [quditResMidSelfKerrBlock, siteKerr_eq_singleSite, siteNum_eq_singleSite]
      exact ((commute_siteOp_of_val_ne n hx _ _).mul_right
        (commute_siteOp_of_val_ne n hy _ _)).smul_left _ |>.neg_left
    rw [quditResCrossKerrBlock_def]
    have hc (x y : Fin d) (hx : 2 * a + 1 ≠ x.1) (hy : 2 * a + 1 ≠ y.1) (c : ℂ) :
        Commute (quditResMidSelfKerrBlock n a ha ξSelf)
          (c • (((siteLoweringOp n x)ᴴ * siteLoweringOp n x) *
            ((siteLoweringOp n y)ᴴ * siteLoweringOp n y))) :=
      (hnum_comm hx hy).smul_right c
    dsimp only
    exact ((hc _ _ (by dsimp; omega) (by dsimp; omega) _).sub_right
      (hc _ _ (by dsimp; omega) (by dsimp; omega) _)).sub_right
      (hc _ _ (by dsimp; omega) (by dsimp; omega) _)
  split_ifs with hr hr'
  · rcases lt_trichotomy r.1 r'.1 with hlt | heq | hgt
    · have hdist : r.1 + 1 < r'.1 := by omega
      exact ((hmid_comm _ _ hdist).add_right (hmid_ck _ _ (Or.inl hdist))).add_left
        ((hmid_ck _ _ (Or.inr hdist)).symm.add_right
          (commute_quditResCrossKerrBlock_of_dist n _ _ (Or.inl hdist) ξCross))
    · rw [Fin.ext heq]
    · have hdist : r'.1 + 1 < r.1 := by omega
      exact (((hmid_comm _ _ hdist).symm).add_right (hmid_ck _ _ (Or.inr hdist))).add_left
        ((hmid_ck _ _ (Or.inl hdist)).symm.add_right
          (commute_quditResCrossKerrBlock_of_dist n _ _ (Or.inr hdist) ξCross))
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Pairwise commutativity of the summands in `quditResDriftSector2Repaired`. -/
theorem commute_quditResDriftSector2Repaired_term {d : ℕ} (n : Fin d → ℕ) (ξSelf : Fin d → ℝ)
    (ξCross : Fin d → Fin d → ℝ) (r r' : Fin ((d - 1) / 2)) :
    Commute
      (if r.1 % 2 = 0 then
        quditResSelfKerrBlock n r.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r.1 (by omega) ξCross
      else 0)
      (if r'.1 % 2 = 0 then
        quditResSelfKerrBlock n r'.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r'.1 (by omega) ξCross
      else 0) := by
  split_ifs with hr hr'
  · rcases lt_trichotomy r.1 r'.1 with hlt | heq | hgt
    · exact commute_quditResSelfKerr_add_crossKerr_of_dist n (by omega) (by omega)
        (Or.inl (by omega)) ξSelf ξCross
    · rw [Fin.ext heq]
    · exact commute_quditResSelfKerr_add_crossKerr_of_dist n (by omega) (by omega)
        (Or.inr (by omega)) ξSelf ξCross
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Exact product-exponential factorization of the repaired Sector 1 drift Hamiltonian. -/
theorem schrodingerFlow_quditResDriftSector1Repaired {d : ℕ} (n : Fin d → ℕ) (h : ℝ)
    (ξSelf : Fin d → ℝ) (ξCross : Fin d → Fin d → ℝ) :
    schrodingerFlow h (quditResDriftSector1Repaired n ξSelf ξCross) =
      (List.ofFn fun r : Fin ((d - 1) / 2) ↦
        if r.1 % 2 = 1 then
          schrodingerFlow h
            (quditResMidSelfKerrBlock n r.1 (by omega) ξSelf +
              quditResCrossKerrBlock n r.1 (by omega) ξCross)
        else 1).prod := by
  let Hsub : Fin ((d - 1) / 2) → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun r ↦
    if r.1 % 2 = 1 then
      quditResMidSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0
  change schrodingerFlow h (∑ r : Fin ((d - 1) / 2), Hsub r) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub
    (commute_quditResDriftSector1Repaired_term n ξSelf ξCross)]
  congr 2; funext r; dsimp only [Hsub]; split_ifs
  · rfl
  · exact schrodingerFlow_zero_right h

/-- Exact product-exponential factorization of the repaired Sector 2 drift Hamiltonian. -/
theorem schrodingerFlow_quditResDriftSector2Repaired {d : ℕ} (n : Fin d → ℕ) (h : ℝ)
    (ξSelf : Fin d → ℝ) (ξCross : Fin d → Fin d → ℝ) :
    schrodingerFlow h (quditResDriftSector2Repaired n ξSelf ξCross) =
      (List.ofFn fun r : Fin ((d - 1) / 2) ↦
        if r.1 % 2 = 0 then
          schrodingerFlow h
            (quditResSelfKerrBlock n r.1 (by omega) ξSelf +
              quditResCrossKerrBlock n r.1 (by omega) ξCross)
        else 1).prod := by
  let Hsub : Fin ((d - 1) / 2) → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun r ↦
    if r.1 % 2 = 0 then
      quditResSelfKerrBlock n r.1 (by omega) ξSelf +
        quditResCrossKerrBlock n r.1 (by omega) ξCross
    else 0
  change schrodingerFlow h (∑ r : Fin ((d - 1) / 2), Hsub r) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub
    (commute_quditResDriftSector2Repaired_term n ξSelf ξCross)]
  congr 2; funext r; dsimp only [Hsub]; split_ifs
  · rfl
  · exact schrodingerFlow_zero_right h

private lemma quditResChainEdgesAux_sum {d : ℕ} (n : Fin d → ℕ) (ξCross : Fin d → Fin d → ℝ)
    (m : ℕ) :
    let edgeOp : Fin d × Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun pq ↦
      ((ξCross pq.1 pq.2 : ℝ) : ℂ) •
        (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
          ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))
    (-((quditResChainEdgesAux d m).map edgeOp).sum) =
      ∑ r ∈ Finset.range m,
        if h : 2 * r + 2 < d then quditResCrossKerrBlock n r h ξCross else 0 := by
  intro edgeOp
  induction m with
  | zero => simp [quditResChainEdgesAux]
  | succ m ih =>
    rw [quditResChainEdgesAux, List.map_append, List.sum_append, neg_add, ih,
      Finset.sum_range_succ]
    congr 1
    split_ifs with h
    · simp only [tripleEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, edgeOp, quditResCrossKerrBlock_def, neg_smul]
      abel
    · simp

private lemma range_selfKerr_partition_sum {G : Type*} [AddCommMonoid G] (S : ℕ → G) (m : ℕ) :
    (∑ r ∈ Finset.range (2 * m + 1),
        if r % 2 = 1 then S (2 * r + 1)
        else S (2 * r) + S (2 * r + 1) + S (2 * r + 2)) =
      ∑ q ∈ Finset.range (4 * m + 3), S q := by
  induction m with
  | zero => simp [Finset.sum_range_succ, add_assoc]
  | succ m ih =>
    have heq1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    have hmod1 : (2 * m + 1) % 2 = 1 := by omega
    have hmod2 : (2 * m + 2) % 2 = 0 := by omega
    have hstep : ∑ q ∈ Finset.range (4 * (m + 1) + 3), S q =
        ∑ q ∈ Finset.range (4 * m + 3), S q +
          (S (4 * m + 3) + S (4 * m + 4) + S (4 * m + 5) + S (4 * m + 6)) := by
      rw [show 4 * (m + 1) + 3 = (4 * m + 3) + 4 by omega, Finset.sum_range_add]
      conv_lhs =>
        rhs
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [heq1, Finset.sum_range_succ, Finset.sum_range_succ, ih, hstep]
    simp only [hmod1, hmod2, ↓reduceIte, zero_ne_one]
    rw [show 2 * (2 * m + 1) + 1 = 4 * m + 3 by omega,
      show 2 * (2 * m + 1 + 1) = 4 * m + 4 by omega,
      show 4 * m + 4 + 1 = 4 * m + 5 by omega,
      show 4 * m + 4 + 2 = 4 * m + 6 by omega]
    abel

/-- Exact repaired drift partition identity (Appendix E, Eqs. (E.5)–(E.7)): for every odd resonator
chain `d = 4 * k + 3` (`k = 2` gives `d = 11`) under rotating-frame resonance `ωRot = ω`,
`quditResDriftSector1Repaired + quditResDriftSector2Repaired = quditResDeviceHamiltonian`. -/
theorem quditResDriftSector1Repaired_add_sector2Repaired_eq {k : ℕ}
    (n : Fin (4 * k + 3) → ℕ) (ω ξSelf : Fin (4 * k + 3) → ℝ)
    (ξCross : Fin (4 * k + 3) → Fin (4 * k + 3) → ℝ) :
    quditResDriftSector1Repaired n ξSelf ξCross + quditResDriftSector2Repaired n ξSelf ξCross =
      quditResDeviceHamiltonian n ω ω ξSelf (quditResChainEdges (4 * k + 3)) ξCross := by
  let d := 4 * k + 3
  have hm : (d - 1) / 2 = 2 * k + 1 := by dsimp [d]; omega
  let skSite : Fin d → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun q ↦
    -(((ξSelf q / 2 : ℝ) : ℂ) • (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2))
  let S : ℕ → Matrix (MultiIndex n) (MultiIndex n) ℂ := fun q ↦
    if h : q < d then skSite ⟨q, h⟩ else 0
  have hck_sum : (∑ r : Fin ((d - 1) / 2), quditResCrossKerrBlock n r.1 (by omega) ξCross) =
      -((quditResChainEdges d).map fun pq ↦
        ((ξCross pq.1 pq.2 : ℝ) : ℂ) •
          (((siteLoweringOp n pq.1)ᴴ * siteLoweringOp n pq.1) *
            ((siteLoweringOp n pq.2)ᴴ * siteLoweringOp n pq.2))).sum := by
    rw [quditResChainEdges, quditResChainEdgesAux_sum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < (d - 1) / 2 := Finset.mem_range.mp hr
    have hr2 : 2 * r + 2 < d := by omega
    simp [hlt, hr2]
  have hsk_sum : (∑ r : Fin ((d - 1) / 2),
      if r.1 % 2 = 1 then quditResMidSelfKerrBlock n r.1 (by omega) ξSelf
      else quditResSelfKerrBlock n r.1 (by omega) ξSelf) = ∑ q : Fin d, skSite q := by
    have hlhs : (∑ r : Fin ((d - 1) / 2),
        if r.1 % 2 = 1 then quditResMidSelfKerrBlock n r.1 (by omega) ξSelf
        else quditResSelfKerrBlock n r.1 (by omega) ξSelf) =
        ∑ r ∈ Finset.range (2 * k + 1),
          if r % 2 = 1 then S (2 * r + 1)
          else S (2 * r) + S (2 * r + 1) + S (2 * r + 2) := by
      rw [Finset.sum_fin_eq_sum_range]
      rw [show Finset.range ((d - 1) / 2) = Finset.range (2 * k + 1) from congr_arg Finset.range hm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < (d - 1) / 2 := hm ▸ Finset.mem_range.mp hr
      have hr2 : 2 * r + 2 < d := by omega
      have hmid : quditResMidSelfKerrBlock n r hr2 ξSelf = S (2 * r + 1) := by
        simp [quditResMidSelfKerrBlock, S, skSite, show 2 * r + 1 < d by omega]
      have hfull : quditResSelfKerrBlock n r hr2 ξSelf =
          S (2 * r) + S (2 * r + 1) + S (2 * r + 2) := by
        simp only [quditResSelfKerrBlock_def, S, skSite, show 2 * r < d by omega,
          show 2 * r + 1 < d by omega, hr2, ↓reduceDIte]
        abel
      simp only [hr', ↓reduceDIte, hmid, hfull]
    have hrhs : (∑ q : Fin d, skSite q) = ∑ q ∈ Finset.range (4 * k + 3), S q := by
      rw [Finset.sum_fin_eq_sum_range]
    rw [hlhs, hrhs, range_selfKerr_partition_sum]
  dsimp only [quditResDriftSector1Repaired, quditResDriftSector2Repaired, quditResDriftSector2Paper]
  rw [← Finset.sum_add_distrib]
  have hsplit : (∑ r : Fin ((d - 1) / 2),
      ((if r.1 % 2 = 1 then quditResMidSelfKerrBlock n r.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r.1 (by omega) ξCross else 0) +
        (if r.1 % 2 = 0 then quditResSelfKerrBlock n r.1 (by omega) ξSelf +
          quditResCrossKerrBlock n r.1 (by omega) ξCross else 0))) =
      (∑ r : Fin ((d - 1) / 2),
        if r.1 % 2 = 1 then quditResMidSelfKerrBlock n r.1 (by omega) ξSelf
        else quditResSelfKerrBlock n r.1 (by omega) ξSelf) +
        (∑ r : Fin ((d - 1) / 2), quditResCrossKerrBlock n r.1 (by omega) ξCross) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm0 | hm1
    · simp [hm0]
    · simp [hm1]
  rw [hsplit, hsk_sum, hck_sum]
  rw [quditResDeviceHamiltonian_def]
  have hω : (∑ q : Fin d,
      (((ω q - ω q : ℝ) : ℂ) • ((siteLoweringOp n q)ᴴ * siteLoweringOp n q) -
        ((ξSelf q / 2 : ℝ) : ℂ) •
          (((siteLoweringOp n q)ᴴ) ^ 2 * (siteLoweringOp n q) ^ 2))) =
      ∑ q : Fin d, skSite q := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [skSite]
  rw [hω, sub_eq_add_neg]

open scoped Matrix.Norms.Operator in
/-- End-to-end nested Strang TEBD error bound for the repaired qudit-resonator chain
(Appendix E, Eqs. (E.13)–(E.14)): sandwiching a compressed device propagator `Ud` satisfying
`‖Matrix.of Ud.eval - strangFlow h H₁ H₂‖ ≤ τ_d` between rank-1 `controlFlowMPO` factors yields a
second-order `O(|h|^3)` + `O(τ_d)` approximation of `schrodingerFlow h (H_d + H_c)`. -/
theorem quditResChain_nestedStrang_error_le {k : ℕ}
    (n : Fin (4 * k + 3) → ℕ) (ω ξSelf : Fin (4 * k + 3) → ℝ)
    (ξCross : Fin (4 * k + 3) → Fin (4 * k + 3) → ℝ) (ctrl : Fin (4 * k + 3) → ℂ)
    (h : ℝ) {b : Fin (4 * k + 4) → ℕ} [NeZero (b 0)] [NeZero (b (Fin.last (4 * k + 3)))]
    (Ud : TTOperator (4 * k + 3) n n b ℂ) {τ_d : ℝ}
    (hτ : ‖Matrix.of Ud.eval -
        strangFlow h (quditResDriftSector1Repaired n ξSelf ξCross)
          (quditResDriftSector2Repaired n ξSelf ξCross)‖ ≤ τ_d) :
    let H₁ := quditResDriftSector1Repaired n ξSelf ξCross
    let H₂ := quditResDriftSector2Repaired n ξSelf ξCross
    let H₃ := quditResControlHamiltonian n ctrl
    let Hd := quditResDeviceHamiltonian n ω ω ξSelf (quditResChainEdges (4 * k + 3)) ξCross
    let propMPO := ((controlFlowMPO n (h / 2) ctrl).comp Ud).comp (controlFlowMPO n (h / 2) ctrl)
    ‖Matrix.of propMPO.eval - schrodingerFlow h (Hd + H₃)‖ ≤
      max ‖(1 : Matrix (MultiIndex n) (MultiIndex n) ℂ)‖ 1 ^ 2 *
          Real.exp (|h| * ‖H₃‖) * τ_d +
        (1 / 3 : ℝ) * max ‖(1 : Matrix (MultiIndex n) (MultiIndex n) ℂ)‖ 1 ^ 7 *
          (‖H₁‖ + ‖H₂‖ + ‖H₃‖) ^ 3 * |h| ^ 3 *
          Real.exp (|h| * (‖H₁‖ + ‖H₂‖ + ‖H₃‖)) := by
  intro H₁ H₂ H₃ Hd propMPO
  have hsum : H₁ + H₂ + H₃ = Hd + H₃ := by
    rw [quditResDriftSector1Repaired_add_sector2Repaired_eq]
  rw [← hsum]
  change ‖Matrix.of (((controlFlowMPO n (h / 2) ctrl).comp Ud).comp
      (controlFlowMPO n (h / 2) ctrl)).eval - schrodingerFlow h (H₁ + H₂ + H₃)‖ ≤ _
  rw [eval_controlFlowMPO_sandwich]
  exact norm_compressedDeviceStrang_sub_schrodingerFlow_le h H₁ H₂ H₃ (Matrix.of Ud.eval) hτ

private lemma singleSite_num_diag {d : ℕ} (n : Fin d → ℕ) (p : Fin d) (ket : MultiIndex n) :
    ((siteLoweringOp n p)ᴴ * siteLoweringOp n p) ket ket = (((ket p).1 : ℕ) : ℂ) := by
  rw [siteNum_eq_singleSite, singleSiteMatrix_apply,
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn fun _ _ ↦ rfl),
    conjTranspose_bosonAnnihilate_mul_self, bosonNumber_apply]
  simp

private lemma singleSite_kerr_diag {d : ℕ} (n : Fin d → ℕ) (p : Fin d) (ket : MultiIndex n) :
    (((siteLoweringOp n p)ᴴ) ^ 2 * (siteLoweringOp n p) ^ 2) ket ket =
      ((ket p).1 : ℂ) * (((ket p).1 : ℂ) - 1) := by
  rw [siteKerr_eq_singleSite, singleSiteMatrix_apply,
    ite_eq_left_iff.mpr fun hn ↦ False.elim (hn fun _ _ ↦ rfl),
    conjTranspose_sq_bosonAnnihilate_mul_sq, bosonSelfKerr_apply]
  simp

private lemma singleSite_num_mul_diag {d : ℕ} (n : Fin d → ℕ) {p q : Fin d} (hpq : p ≠ q)
    (ket : MultiIndex n) :
    (((siteLoweringOp n p)ᴴ * siteLoweringOp n p) *
      ((siteLoweringOp n q)ᴴ * siteLoweringOp n q)) ket ket =
        (((ket p).1 : ℕ) : ℂ) * (((ket q).1 : ℕ) : ℂ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ket]
  · rw [singleSite_num_diag, singleSite_num_diag]
  · intro m _ hm
    have hnot : ¬ (∀ r ≠ p, ket r = m r) ∨ ¬ (∀ r ≠ q, m r = ket r) := by
      by_contra h; push Not at h
      exact hm (funext fun r ↦ by
        by_cases hrp : r = p
        · rw [hrp]; exact h.2 p hpq
        · exact (h.1 r hrp).symm)
    rcases hnot with h1 | h2
    · have h0 : ((siteLoweringOp n p)ᴴ * siteLoweringOp n p) ket m = 0 := by
        rw [siteNum_eq_singleSite, singleSiteMatrix_apply]
        exact ite_eq_right_iff.mpr fun hn ↦ False.elim (h1 hn)
      rw [h0, zero_mul]
    · have h0 : ((siteLoweringOp n q)ᴴ * siteLoweringOp n q) m ket = 0 := by
        rw [siteNum_eq_singleSite, singleSiteMatrix_apply]
        exact ite_eq_right_iff.mpr fun hn ↦ False.elim (h2 hn)
      rw [h0, mul_zero]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

private lemma quditResCrossKerrBlock_ket_diag_eq_zero (ξCross : Fin 11 → Fin 11 → ℝ)
    (ket : MultiIndex quditResChainDims) (q₀ : Fin 11)
    (hother : ∀ q : Fin 11, q ≠ q₀ → (ket q).1 = 0)
    (r : ℕ) (hr : 2 * r + 2 < 11) :
    quditResCrossKerrBlock quditResChainDims r hr ξCross ket ket = 0 := by
  rw [quditResCrossKerrBlock_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hp01 : (⟨2 * r, by omega⟩ : Fin 11) ≠ ⟨2 * r + 1, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hp12 : (⟨2 * r + 1, by omega⟩ : Fin 11) ≠ ⟨2 * r + 2, hr⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hp02 : (⟨2 * r, by omega⟩ : Fin 11) ≠ ⟨2 * r + 2, hr⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  rw [singleSite_num_mul_diag _ hp01, singleSite_num_mul_diag _ hp12,
    singleSite_num_mul_diag _ hp02]
  have hz : ∀ a b : Fin 11, a ≠ b →
      (((ket a).1 : ℕ) : ℂ) * (((ket b).1 : ℕ) : ℂ) = 0 := fun a b hab ↦ by
    by_cases ha : a = q₀
    · simp [hother b fun hb ↦ hab (ha.trans hb.symm)]
    · simp [hother a ha]
  rw [hz _ _ hp01, hz _ _ hp12, hz _ _ hp02]; ring

private lemma singleSite_kerr_diag_eq_zero_of_ne (ket : MultiIndex quditResChainDims)
    (q₀ : Fin 11) (hother : ∀ q : Fin 11, q ≠ q₀ → (ket q).1 = 0)
    {q : Fin 11} (hq : q ≠ q₀) :
    (((siteLoweringOp quditResChainDims q)ᴴ) ^ 2 *
      (siteLoweringOp quditResChainDims q) ^ 2) ket ket = 0 := by
  rw [singleSite_kerr_diag, hother q hq]; simp

private lemma deviceHamiltonian_ket_single_two_diag (ω ξSelf : Fin 11 → ℝ)
    (ξCross : Fin 11 → Fin 11 → ℝ) (ket : MultiIndex quditResChainDims) (q₀ : Fin 11)
    (hother : ∀ q : Fin 11, q ≠ q₀ → (ket q).1 = 0) (hq₀ : (ket q₀).1 = 2) :
    quditResDeviceHamiltonian quditResChainDims ω ω ξSelf (quditResChainEdges 11) ξCross
        ket ket = -((ξSelf q₀ : ℝ) : ℂ) := by
  rw [← quditResDriftSector1Repaired_add_sector2Repaired_eq (k := 2) quditResChainDims ω ξSelf
    ξCross]
  have hck0 := quditResCrossKerrBlock_ket_diag_eq_zero ξCross ket q₀ hother
  have hsk0 : ∀ q : Fin 11, q ≠ q₀ →
      (((siteLoweringOp quditResChainDims q)ᴴ) ^ 2 *
        (siteLoweringOp quditResChainDims q) ^ 2) ket ket = 0 :=
    fun q hq ↦ singleSite_kerr_diag_eq_zero_of_ne ket q₀ hother hq
  have hsk_q0 : (((siteLoweringOp quditResChainDims q₀)ᴴ) ^ 2 *
      (siteLoweringOp quditResChainDims q₀) ^ 2) ket ket = 2 := by
    rw [singleSite_kerr_diag, hq₀]; norm_num
  have hkerr : ∀ q : Fin 11,
      (((siteLoweringOp quditResChainDims q)ᴴ) ^ 2 *
        (siteLoweringOp quditResChainDims q) ^ 2) ket ket = if q = q₀ then 2 else 0 := fun q ↦ by
    by_cases h : q = q₀
    · subst h; simp [hsk_q0]
    · simp [h, hsk0 q h]
  dsimp only [quditResDriftSector1Repaired, quditResDriftSector2Repaired,
    quditResDriftSector2Paper]
  rw [Matrix.add_apply]; simp only [Matrix.sum_apply]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
  norm_num [quditResMidSelfKerrBlock, quditResSelfKerrBlock_def, hck0, hkerr]
  fin_cases q₀ <;> simp

private lemma quditResChainDims_pos (k : Fin 11) : 0 < quditResChainDims k := by
  fin_cases k <;> decide

private def ketSingleTwo (q₀ : Fin 11) (hdim : 2 < quditResChainDims q₀) :
    MultiIndex quditResChainDims :=
  fun k ↦ if h : k = q₀ then ⟨2, h ▸ hdim⟩ else ⟨0, quditResChainDims_pos k⟩

private lemma ketSingleTwo_self (q₀ : Fin 11) (hdim : 2 < quditResChainDims q₀) :
    (ketSingleTwo q₀ hdim q₀).1 = 2 := by simp [ketSingleTwo]

private lemma ketSingleTwo_ne (q₀ : Fin 11) (hdim : 2 < quditResChainDims q₀)
    {q : Fin 11} (hq : q ≠ q₀) : (ketSingleTwo q₀ hdim q).1 = 0 := by
  simp [ketSingleTwo, hq]

/-- Standing-assumption counterexample for Appendix E, Eqs. (E.5)–(E.7) on the 11-site
qudit-resonator chain: both the literal 1-based sector decomposition (`quditResDriftSector1Paper +
quditResDriftSector2Paper`, omitting resonator sites `3` and `7`, i.e., 1-based resonators `4` and
`8`) and the 0-based parity sum (`quditResDriftSector1 + quditResDriftSector2`, omitting site `0`)
differ strictly from `quditResDeviceHamiltonian` whenever the corresponding site has nonzero
self-Kerr coupling (`ξSelf 3 ≠ 0` or `ξSelf 0 ≠ 0`). -/
theorem quditResDriftSector1Paper_add_sector2Paper_ne_deviceHamiltonian
    (ω ξSelf : Fin 11 → ℝ) (ξCross : Fin 11 → Fin 11 → ℝ) :
    (ξSelf ⟨3, by decide⟩ ≠ 0 →
      quditResDriftSector1Paper quditResChainDims ξCross +
          quditResDriftSector2Paper quditResChainDims ξSelf ξCross ≠
        quditResDeviceHamiltonian quditResChainDims ω ω ξSelf (quditResChainEdges 11) ξCross) ∧
    (ξSelf ⟨0, by decide⟩ ≠ 0 →
      quditResDriftSector1 quditResChainDims ξCross +
          quditResDriftSector2 quditResChainDims ξSelf ξCross ≠
        quditResDeviceHamiltonian quditResChainDims ω ω ξSelf (quditResChainEdges 11) ξCross) := by
  refine ⟨fun hξ heq ↦ ?_, fun hξ heq ↦ ?_⟩
  · let q3 : Fin 11 := ⟨3, by decide⟩
    let ket3 := ketSingleTwo q3 (by decide)
    have hnot3 : ∀ q : Fin 11, q ≠ q3 → (ket3 q).1 = 0 := fun _ hq ↦ ketSingleTwo_ne q3 _ hq
    have hR := deviceHamiltonian_ket_single_two_diag ω ξSelf ξCross ket3 q3 hnot3
      (ketSingleTwo_self q3 _)
    have hck0 := quditResCrossKerrBlock_ket_diag_eq_zero ξCross ket3 q3 hnot3
    have hsk0 : ∀ q : Fin 11, q.1 ≠ 3 →
        (((siteLoweringOp quditResChainDims q)ᴴ) ^ 2 *
          (siteLoweringOp quditResChainDims q) ^ 2) ket3 ket3 = 0 := fun q hq ↦
      singleSite_kerr_diag_eq_zero_of_ne ket3 q3 hnot3 fun h ↦ hq (congr_arg Fin.val h)
    have hL : (quditResDriftSector1Paper quditResChainDims ξCross +
        quditResDriftSector2Paper quditResChainDims ξSelf ξCross) ket3 ket3 = 0 := by
      dsimp only [quditResDriftSector1Paper, quditResDriftSector2Paper]
      rw [Matrix.add_apply]; simp only [Matrix.sum_apply]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
      norm_num [quditResSelfKerrBlock_def, hck0, hsk0]
    have hval := congrFun (congrFun heq ket3) ket3
    rw [hL, hR] at hval
    exact hξ (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hval.symm))
  · let q0 : Fin 11 := ⟨0, by decide⟩
    let ket0 := ketSingleTwo q0 (by decide)
    have hnot0 : ∀ q : Fin 11, q ≠ q0 → (ket0 q).1 = 0 := fun _ hq ↦ ketSingleTwo_ne q0 _ hq
    have hR := deviceHamiltonian_ket_single_two_diag ω ξSelf ξCross ket0 q0 hnot0
      (ketSingleTwo_self q0 _)
    have hck0 := quditResCrossKerrBlock_ket_diag_eq_zero ξCross ket0 q0 hnot0
    have hsk0 : ∀ q : Fin 11, q.1 ≠ 0 →
        (((siteLoweringOp quditResChainDims q)ᴴ) ^ 2 *
          (siteLoweringOp quditResChainDims q) ^ 2) ket0 ket0 = 0 := fun q hq ↦
      singleSite_kerr_diag_eq_zero_of_ne ket0 q0 hnot0 fun h ↦ hq (congr_arg Fin.val h)
    have hL : (quditResDriftSector1 quditResChainDims ξCross +
        quditResDriftSector2 quditResChainDims ξSelf ξCross) ket0 ket0 = 0 := by
      dsimp only [quditResDriftSector1, quditResDriftSector2]
      rw [Matrix.add_apply]; simp only [Matrix.sum_apply]; rw [Fin.sum_univ_five, Fin.sum_univ_five]
      norm_num [quditResSelfKerrBlock_def, hck0, hsk0]
    have hval := congrFun (congrFun heq ket0) ket0
    rw [hL, hR] at hval
    exact hξ (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hval.symm))

/-- Expected energy level `⟨j_q⟩(ρ) = ∑_{j} j_q * ρ_{j, j}` of subsystem `q` in state `ρ`. -/
def expectedEnergyLevel {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (q : Fin d) : ℝ :=
  ∑ i : MultiIndex n, (i q).1 * (ρ i i).re

/-- Definitional expansion of `expectedEnergyLevel`. -/
theorem expectedEnergyLevel_def {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (q : Fin d) :
    expectedEnergyLevel ρ q = ∑ i : MultiIndex n, (i q).1 * (ρ i i).re :=
  rfl

/-- For a pure computational-basis ket `ρ = |b⟩⟨b|`, `expectedEnergyLevel ρ q = (b q).1`. -/
theorem expectedEnergyLevel_pure_basis {d : ℕ} {n : Fin d → ℕ} (b : MultiIndex n) (q : Fin d) :
    let v : MultiIndex n → ℂ := Pi.single b 1
    expectedEnergyLevel (Matrix.vecMulVec v (star v)) q = (b q).1 := by
  intro v
  rw [expectedEnergyLevel_def, Finset.sum_eq_single b]
  · simp [v, Matrix.vecMulVec_apply]
  · intro i _ hne
    have hv0 : v i = 0 := Pi.single_eq_of_ne (M := fun _ ↦ ℂ) hne 1
    simp [Matrix.vecMulVec_apply, hv0]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- Forward 3-transmon CNOT state map on `(j₁, j_R, j₂) ∈ Fin 4 × Fin 10 × Fin 4`:
when `j_R = 0` and `j₁ ∈ {0, 1}`, flips `j₂` in `{0, 1}` if `j₁ = 1` and leaves other levels
fixed (`CNOT_{1→2}`). -/
def quditResCNOT (x : Fin 4 × Fin 10 × Fin 4) : Fin 4 × Fin 10 × Fin 4 :=
  if x.2.1 = 0 ∧ (x.1 = 1) ∧ (x.2.2 = 0 ∨ x.2.2 = 1) then
    (x.1, x.2.1, if x.2.2 = 0 then 1 else 0)
  else x

/-- Reverse-controlled 3-transmon CNOT state map (`CNOT_{2→1}`): when `j_R = 0` and `j₂ = 1`,
flips `j₁ ∈ {0, 1}` and leaves other levels fixed. -/
def quditResCNOTRev (x : Fin 4 × Fin 10 × Fin 4) : Fin 4 × Fin 10 × Fin 4 :=
  if x.2.1 = 0 ∧ (x.2.2 = 1) ∧ (x.1 = 0 ∨ x.1 = 1) then
    (if x.1 = 0 then 1 else 0, x.2.1, x.2.2)
  else x

/-- Total Hilbert-space dimension of the 11-site qudit-resonator chain equals `4^6 * 10^5`. -/
theorem card_multiIndex_quditResChainDims :
    Fintype.card (MultiIndex quditResChainDims) = 4 ^ 6 * 10 ^ 5 := by
  rw [card_multiIndex]
  decide

/-- Initial 11-site computational basis bitstring `|ψ₀⟩ = |00101000101⟩`. -/
def quditResInitState : Fin 11 → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0
  | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 1

/-- Target 11-site computational basis bitstring `|ψ̂⟩ = |10101000100⟩` obtained after
`CNOT_{21} CNOT_{43} CNOT_{56}`. -/
def quditResTargetState : Fin 11 → ℕ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 | 5 => 0
  | 6 => 0 | 7 => 0 | 8 => 1 | 9 => 0 | 10 => 0

/-- Simultaneous three-gate action `CNOT_{21} CNOT_{43} CNOT_{56} |00101000101⟩ = |10101000100⟩`
on the 11-site qudit-resonator chain (qudits at 0-based indices `0, 2, 4, 6, 8, 10`, resonators at
`1, 3, 5, 7, 9`). -/
theorem quditResChain_cnot_target :
    let b0 : Fin 4 × Fin 10 × Fin 4 := (⟨quditResInitState 0, by decide⟩,
      ⟨quditResInitState 1, by decide⟩, ⟨quditResInitState 2, by decide⟩)
    let b1 : Fin 4 × Fin 10 × Fin 4 := (⟨quditResInitState 4, by decide⟩,
      ⟨quditResInitState 5, by decide⟩, ⟨quditResInitState 6, by decide⟩)
    let b2 : Fin 4 × Fin 10 × Fin 4 := (⟨quditResInitState 8, by decide⟩,
      ⟨quditResInitState 9, by decide⟩, ⟨quditResInitState 10, by decide⟩)
    let out0 := quditResCNOTRev b0
    let out1 := quditResCNOTRev b1
    let out2 := quditResCNOT b2
    (out0.1.1 = quditResTargetState 0 ∧ out0.2.1.1 = quditResTargetState 1 ∧
        out0.2.2.1 = quditResTargetState 2) ∧
      (out1.1.1 = quditResTargetState 4 ∧ out1.2.1.1 = quditResTargetState 5 ∧
        out1.2.2.1 = quditResTargetState 6) ∧
      (out2.1.1 = quditResTargetState 8 ∧ out2.2.1.1 = quditResTargetState 9 ∧
        out2.2.2.1 = quditResTargetState 10) := by
  decide

/-- Forward three-transmon computational-subspace CNOT operator
`|000⟩⟨000| + |001⟩⟨001| + |100⟩⟨101| + |101⟩⟨100|` on `Fin 4 × Fin 10 × Fin 4` (Eq. (6.16)). -/
def quditResCNOTMatrix : Matrix (Fin 4 × Fin 10 × Fin 4) (Fin 4 × Fin 10 × Fin 4) ℂ :=
  Matrix.single (0, 0, 0) (0, 0, 0) 1 + Matrix.single (0, 0, 1) (0, 0, 1) 1 +
    Matrix.single (1, 0, 0) (1, 0, 1) 1 + Matrix.single (1, 0, 1) (1, 0, 0) 1

/-- Reverse-controlled three-transmon computational-subspace CNOT operator (`CNOT_{2→1}`, with the
right qudit controlling the left qudit while the middle resonator is in `|0⟩`):
`|000⟩⟨000| + |100⟩⟨100| + |001⟩⟨101| + |101⟩⟨001|`. -/
def quditResCNOTRevMatrix : Matrix (Fin 4 × Fin 10 × Fin 4) (Fin 4 × Fin 10 × Fin 4) ℂ :=
  Matrix.single (0, 0, 0) (0, 0, 0) 1 + Matrix.single (1, 0, 0) (1, 0, 0) 1 +
    Matrix.single (0, 0, 1) (1, 0, 1) 1 + Matrix.single (1, 0, 1) (0, 0, 1) 1

/-- Initial 11-site computational basis multi-index `|ψ₀⟩ = |00101000101⟩` in
`MultiIndex quditResChainDims`. -/
def quditResInitBasis : MultiIndex quditResChainDims :=
  fun k ↦ ⟨quditResInitState k, by revert k; decide⟩

/-- Target 11-site computational basis multi-index `|ψ̂⟩ = |10101000100⟩` in
`MultiIndex quditResChainDims`. -/
def quditResTargetBasis : MultiIndex quditResChainDims :=
  fun k ↦ ⟨quditResTargetState k, by revert k; decide⟩

private def quditResMidBasis : MultiIndex quditResChainDims :=
  fun k ↦ if k = 10 then ⟨0, by revert k; decide⟩ else quditResInitBasis k

private lemma quditResCNOTMatrix_mulVec_101 :
    quditResCNOTMatrix *ᵥ Pi.single ((1, 0, 1) : Fin 4 × Fin 10 × Fin 4) (1 : ℂ) =
      Pi.single (1, 0, 0) (1 : ℂ) := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hx : x = (1, 0, 0)
  · subst hx; simp [quditResCNOTMatrix]
  · simp [quditResCNOTMatrix, hx, Ne.symm hx]

private lemma quditResCNOTRevMatrix_mulVec_100 :
    quditResCNOTRevMatrix *ᵥ Pi.single ((1, 0, 0) : Fin 4 × Fin 10 × Fin 4) (1 : ℂ) =
      Pi.single (1, 0, 0) (1 : ℂ) := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hx : x = (1, 0, 0)
  · subst hx; simp [quditResCNOTRevMatrix]
  · simp [quditResCNOTRevMatrix, hx, Ne.symm hx]

private lemma quditResCNOTRevMatrix_mulVec_001 :
    quditResCNOTRevMatrix *ᵥ Pi.single ((0, 0, 1) : Fin 4 × Fin 10 × Fin 4) (1 : ℂ) =
      Pi.single (1, 0, 1) (1 : ℂ) := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hx : x = (1, 0, 1)
  · subst hx; simp [quditResCNOTRevMatrix]
  · simp [quditResCNOTRevMatrix, hx, Ne.symm hx]

/-- Local dimension equality at site `0` of `quditResChainDims`. -/
theorem quditResChainDims_eq_0 : quditResChainDims ⟨0, by decide⟩ = 4 := rfl
/-- Local dimension equality at site `1` of `quditResChainDims`. -/
theorem quditResChainDims_eq_1 : quditResChainDims ⟨0 + 1, by decide⟩ = 10 := rfl
/-- Local dimension equality at site `2` of `quditResChainDims`. -/
theorem quditResChainDims_eq_2 : quditResChainDims ⟨0 + 2, by decide⟩ = 4 := rfl
/-- Local dimension equality at site `4` of `quditResChainDims`. -/
theorem quditResChainDims_eq_4 : quditResChainDims ⟨4, by decide⟩ = 4 := rfl
/-- Local dimension equality at site `5` of `quditResChainDims`. -/
theorem quditResChainDims_eq_5 : quditResChainDims ⟨4 + 1, by decide⟩ = 10 := rfl
/-- Local dimension equality at site `6` of `quditResChainDims`. -/
theorem quditResChainDims_eq_6 : quditResChainDims ⟨4 + 2, by decide⟩ = 4 := rfl
/-- Local dimension equality at site `8` of `quditResChainDims`. -/
theorem quditResChainDims_eq_8 : quditResChainDims ⟨8, by decide⟩ = 4 := rfl
/-- Local dimension equality at site `9` of `quditResChainDims`. -/
theorem quditResChainDims_eq_9 : quditResChainDims ⟨8 + 1, by decide⟩ = 10 := rfl
/-- Local dimension equality at site `10` of `quditResChainDims`. -/
theorem quditResChainDims_eq_10 : quditResChainDims ⟨8 + 2, by decide⟩ = 4 := rfl

private lemma quditResCNOT_embed_single_101 :
    (adjTripleMatrix quditResChainDims 8 (show 8 + 2 < 11 by decide)
      (Matrix.reindex
        (Equiv.prodCongr (finCongr quditResChainDims_eq_8.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_9.symm)
            (finCongr quditResChainDims_eq_10.symm)))
        (Equiv.prodCongr (finCongr quditResChainDims_eq_8.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_9.symm)
            (finCongr quditResChainDims_eq_10.symm)))
        quditResCNOTMatrix)) *ᵥ Pi.single quditResInitBasis (1 : ℂ) =
      Pi.single quditResMidBasis (1 : ℂ) := by
  let e := Equiv.prodCongr (finCongr quditResChainDims_eq_8.symm)
    (Equiv.prodCongr (finCongr quditResChainDims_eq_9.symm)
      (finCongr quditResChainDims_eq_10.symm))
  refine adjTripleMatrix_mulVec_single quditResChainDims 8 (show 8 + 2 < 11 by decide)
    (quditResCNOTMatrix.reindex e e) quditResInitBasis quditResMidBasis ?_ fun k hk ↦ ?_
  · ext ⟨i₀, i₁, i₂⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinit : e.symm (quditResInitBasis ⟨8, by omega⟩, quditResInitBasis ⟨8 + 1, by omega⟩,
        quditResInitBasis ⟨8 + 2, by decide⟩) = (1, 0, 1) := by
      ext <;> rfl
    have htarg : e.symm (quditResMidBasis ⟨8, by omega⟩, quditResMidBasis ⟨8 + 1, by omega⟩,
        quditResMidBasis ⟨8 + 2, by decide⟩) = (1, 0, 0) := by
      ext <;> rfl
    rw [hinit]
    have hB := congr_fun quditResCNOTMatrix_mulVec_101 (e.symm (i₀, i₁, i₂))
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hB
    change quditResCNOTMatrix (e.symm (i₀, i₁, i₂)) (1, 0, 1) =
      Pi.single (M := fun _ ↦ ℂ)
        (quditResMidBasis ⟨8, by omega⟩, quditResMidBasis ⟨8 + 1, by omega⟩,
          quditResMidBasis ⟨8 + 2, by decide⟩)
        (1 : ℂ) (i₀, i₁, i₂)
    rw [hB]
    by_cases h : (i₀, i₁, i₂) = (quditResMidBasis ⟨8, by omega⟩,
        quditResMidBasis ⟨8 + 1, by omega⟩, quditResMidBasis ⟨8 + 2, by decide⟩)
    · rw [h, Pi.single_eq_same, htarg, Pi.single_eq_same]
    · have hne : e.symm (i₀, i₁, i₂) ≠ (1, 0, 0) := by
        intro heq; apply h
        rw [← htarg] at heq
        exact e.symm.injective heq
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  · have hk10 : k ≠ 10 := fun h ↦ hk.2.2 (by subst h; rfl)
    simp [quditResMidBasis, hk10]

private lemma quditResCNOTRev_embed_single_100 :
    (adjTripleMatrix quditResChainDims 4 (show 4 + 2 < 11 by decide)
      (Matrix.reindex
        (Equiv.prodCongr (finCongr quditResChainDims_eq_4.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_5.symm)
            (finCongr quditResChainDims_eq_6.symm)))
        (Equiv.prodCongr (finCongr quditResChainDims_eq_4.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_5.symm)
            (finCongr quditResChainDims_eq_6.symm)))
        quditResCNOTRevMatrix)) *ᵥ Pi.single quditResMidBasis (1 : ℂ) =
      Pi.single quditResMidBasis (1 : ℂ) := by
  let e := Equiv.prodCongr (finCongr quditResChainDims_eq_4.symm)
    (Equiv.prodCongr (finCongr quditResChainDims_eq_5.symm)
      (finCongr quditResChainDims_eq_6.symm))
  refine adjTripleMatrix_mulVec_single quditResChainDims 4 (show 4 + 2 < 11 by decide)
    (quditResCNOTRevMatrix.reindex e e) quditResMidBasis quditResMidBasis ?_ fun _ _ ↦ rfl
  ext ⟨i₀, i₁, i₂⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hinit : e.symm (quditResMidBasis ⟨4, by omega⟩, quditResMidBasis ⟨4 + 1, by omega⟩,
      quditResMidBasis ⟨4 + 2, by decide⟩) = (1, 0, 0) := by
    ext <;> rfl
  rw [hinit]
  have hB := congr_fun quditResCNOTRevMatrix_mulVec_100 (e.symm (i₀, i₁, i₂))
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hB
  change quditResCNOTRevMatrix (e.symm (i₀, i₁, i₂)) (1, 0, 0) =
    Pi.single (M := fun _ ↦ ℂ)
      (quditResMidBasis ⟨4, by omega⟩, quditResMidBasis ⟨4 + 1, by omega⟩,
        quditResMidBasis ⟨4 + 2, by decide⟩)
      (1 : ℂ) (i₀, i₁, i₂)
  rw [hB]
  by_cases h : (i₀, i₁, i₂) = (quditResMidBasis ⟨4, by omega⟩,
      quditResMidBasis ⟨4 + 1, by omega⟩, quditResMidBasis ⟨4 + 2, by decide⟩)
  · rw [h, Pi.single_eq_same, hinit, Pi.single_eq_same]
  · have hne : e.symm (i₀, i₁, i₂) ≠ (1, 0, 0) := by
      intro heq; apply h
      rw [← hinit] at heq
      exact e.symm.injective heq
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]

private lemma quditResCNOTRev_embed_single_001 :
    (adjTripleMatrix quditResChainDims 0 (show 0 + 2 < 11 by decide)
      (Matrix.reindex
        (Equiv.prodCongr (finCongr quditResChainDims_eq_0.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_1.symm)
            (finCongr quditResChainDims_eq_2.symm)))
        (Equiv.prodCongr (finCongr quditResChainDims_eq_0.symm)
          (Equiv.prodCongr (finCongr quditResChainDims_eq_1.symm)
            (finCongr quditResChainDims_eq_2.symm)))
        quditResCNOTRevMatrix)) *ᵥ Pi.single quditResMidBasis (1 : ℂ) =
      Pi.single quditResTargetBasis (1 : ℂ) := by
  let e := Equiv.prodCongr (finCongr quditResChainDims_eq_0.symm)
    (Equiv.prodCongr (finCongr quditResChainDims_eq_1.symm)
      (finCongr quditResChainDims_eq_2.symm))
  refine adjTripleMatrix_mulVec_single quditResChainDims 0 (show 0 + 2 < 11 by decide)
    (quditResCNOTRevMatrix.reindex e e) quditResMidBasis quditResTargetBasis ?_ fun k hk ↦ ?_
  · ext ⟨i₀, i₁, i₂⟩
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinit : e.symm (quditResMidBasis ⟨0, by omega⟩, quditResMidBasis ⟨0 + 1, by omega⟩,
        quditResMidBasis ⟨0 + 2, by decide⟩) = (0, 0, 1) := by
      ext <;> rfl
    have htarg : e.symm (quditResTargetBasis ⟨0, by omega⟩, quditResTargetBasis ⟨0 + 1, by omega⟩,
        quditResTargetBasis ⟨0 + 2, by decide⟩) = (1, 0, 1) := by
      ext <;> rfl
    rw [hinit]
    have hB := congr_fun quditResCNOTRevMatrix_mulVec_001 (e.symm (i₀, i₁, i₂))
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hB
    change quditResCNOTRevMatrix (e.symm (i₀, i₁, i₂)) (0, 0, 1) =
      Pi.single (M := fun _ ↦ ℂ)
        (quditResTargetBasis ⟨0, by omega⟩, quditResTargetBasis ⟨0 + 1, by omega⟩,
          quditResTargetBasis ⟨0 + 2, by decide⟩)
        (1 : ℂ) (i₀, i₁, i₂)
    rw [hB]
    by_cases h : (i₀, i₁, i₂) = (quditResTargetBasis ⟨0, by omega⟩,
        quditResTargetBasis ⟨0 + 1, by omega⟩, quditResTargetBasis ⟨0 + 2, by decide⟩)
    · rw [h, Pi.single_eq_same, htarg, Pi.single_eq_same]
    · have hne : e.symm (i₀, i₁, i₂) ≠ (1, 0, 1) := by
        intro heq; apply h
        rw [← htarg] at heq
        exact e.symm.injective heq
      rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  · fin_cases k <;> simp_all [quditResTargetBasis, quditResMidBasis, quditResInitBasis,
      quditResTargetState, quditResInitState]

/-- Full `4^6 * 10^5`-dimensional Hilbert-space matrix-vector identity (Eq. (6.19)): applying
`CNOT_{21}`, `CNOT_{43}`, and `CNOT_{56}` embedded via `adjTripleMatrix` to `|00101000101⟩` yields
`|10101000100⟩`. -/
theorem quditResChain_cnot_mulVec :
    let e0 := Equiv.prodCongr (finCongr quditResChainDims_eq_0.symm)
      (Equiv.prodCongr (finCongr quditResChainDims_eq_1.symm)
        (finCongr quditResChainDims_eq_2.symm))
    let e4 := Equiv.prodCongr (finCongr quditResChainDims_eq_4.symm)
      (Equiv.prodCongr (finCongr quditResChainDims_eq_5.symm)
        (finCongr quditResChainDims_eq_6.symm))
    let e8 := Equiv.prodCongr (finCongr quditResChainDims_eq_8.symm)
      (Equiv.prodCongr (finCongr quditResChainDims_eq_9.symm)
        (finCongr quditResChainDims_eq_10.symm))
    let cnot21 := adjTripleMatrix quditResChainDims 0 (show 0 + 2 < 11 by decide)
      (quditResCNOTRevMatrix.reindex e0 e0)
    let cnot43 := adjTripleMatrix quditResChainDims 4 (show 4 + 2 < 11 by decide)
      (quditResCNOTRevMatrix.reindex e4 e4)
    let cnot56 := adjTripleMatrix quditResChainDims 8 (show 8 + 2 < 11 by decide)
      (quditResCNOTMatrix.reindex e8 e8)
    cnot21 *ᵥ (cnot43 *ᵥ (cnot56 *ᵥ Pi.single quditResInitBasis (1 : ℂ))) =
      Pi.single quditResTargetBasis (1 : ℂ) := by
  intro e0 e4 e8 cnot21 cnot43 cnot56
  rw [quditResCNOT_embed_single_101, quditResCNOTRev_embed_single_100,
    quditResCNOTRev_embed_single_001]

end QuditResonatorTEBD

end

end Papers.arxiv_2605_01494
