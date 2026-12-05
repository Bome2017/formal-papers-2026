module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Mauricio Montes, "Categorical
   Perspectives on Chemical Reaction Networks", arXiv:2604.04919 (v1),
   https://arxiv.org/abs/2604.04919v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04919.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Buffering-Index Reduction Without Block Compatibility

This file formalizes a finite, non-degenerate, monomolecular chemical reaction network
`bufferingCounterexampleCRN` with an output-complete subnetwork `bufferingCounterexampleSubnetwork`
satisfying $\lambda(\gamma) = 0$, yet violating $\ker(a_{11}) \le \ker(a_{21})$,
$\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$, categorical Schur direct-sum decomposition,
and the Hirono kernel/cokernel quotient isomorphisms in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_04919.bufferingCounterexampleCRN`,
  `Papers.arxiv_2604_04919.bufferingCounterexampleSubnetwork`,
  `Papers.arxiv_2604_04919.bufferingCounterexampleCRN_stoichMatrix_eq`,
  `Papers.arxiv_2604_04919.isMonomolecular_bufferingCounterexampleCRN`,
  `Papers.arxiv_2604_04919.isOutputComplete_bufferingCounterexampleSubnetwork`,
  `Papers.arxiv_2604_04919.bijective_bufferingCounterexampleCRN_stoichLin`:
  monomolecular network with invertible stoichiometry matrix and output-complete subnetwork.
- `Papers.arxiv_2604_04919.bufferingCounterexample_bufferingIndex_eq_zero`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_not_ker_le`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_not_range_le`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_schurComplement_eq_zero`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_finrank_ker_schur_eq_one`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_stoichArrowIso`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_kerQuotEquiv`,
  `Papers.arxiv_2604_04919.bufferingCounterexample_isEmpty_cokerQuotEquiv`:
  proof that $\lambda(\gamma) = 0$ and output-completeness do not imply categorical Schur
  decomposition or homology quotient reduction without block compatibility.

## Source correspondence

- Chapter 4, Theorems `thm:reduction` (`cat_crn.tex`, lines 508–522) and `thm:Cat_Schur`
  (`cat_crn.tex`, lines 643–649, `arXiv:2604.04919v1`): counterexample demonstrating necessity of
  the block compatibility / surjectivity hypotheses formalized in `Reduction.lean`.

## Formalization notes

See `Papers/arxiv_2604_04919/README.md` (`## Formalization Notes`) for details on the missing
block-compatibility hypotheses in `thm:reduction` and `thm:Cat_Schur` (`cat_crn.tex`, lines
508–522 and 643–649).
-/

public section

namespace Papers.arxiv_2604_04919

open CategoryTheory

/-- Source map of `bufferingCounterexampleCRN`. -/
@[expose] def bufferingCounterexampleSource : Option (Fin 3) → Fin 3 → ℝ
  | none => 0
  | some 0 => Pi.single 0 1
  | some 1 => 0
  | some 2 => 0

/-- Target map of `bufferingCounterexampleCRN`. -/
@[expose] def bufferingCounterexampleTarget : Option (Fin 3) → Fin 3 → ℝ
  | none => 0
  | some 0 => Pi.single 2 1
  | some 1 => Pi.single 0 1
  | some 2 => Pi.single 1 1

/-- Monomolecular CRN with $e_0 : v_0 \to v_2$, $e_1 : \varnothing \to v_0$,
$e_2 : \varnothing \to v_1$. -/
@[expose] def bufferingCounterexampleCRN : CRN.{0} :=
  { V := Fin 3, E := Fin 3, s := bufferingCounterexampleSource, t := bufferingCounterexampleTarget,
    s_none := rfl, t_none := rfl }

/-- Finite species instance on `bufferingCounterexampleCRN.V`. -/
local instance instFintypeBufferingCounterexampleV :
    Fintype bufferingCounterexampleCRN.V :=
  inferInstanceAs (Fintype (Fin 3))

/-- Finite reaction instance on `bufferingCounterexampleCRN.E`. -/
local instance instFintypeBufferingCounterexampleE :
    Fintype bufferingCounterexampleCRN.E :=
  inferInstanceAs (Fintype (Fin 3))

/-- Subnetwork $\gamma = (\{v_0, v_1\}, \{e_0, e_1\})$ of `bufferingCounterexampleCRN`. -/
@[expose] def bufferingCounterexampleSubnetwork : bufferingCounterexampleCRN.Subnetwork :=
  ⟨{(0 : Fin 3), (1 : Fin 3)}, {(0 : Fin 3), (1 : Fin 3)}⟩

/-- Species `2` lies outside `bufferingCounterexampleSubnetwork.Vγ`. -/
private theorem two_notMem_ceVγ :
    ((2 : Fin 3) : bufferingCounterexampleCRN.V) ∉ bufferingCounterexampleSubnetwork.Vγ := by
  rintro (h | h)
  · exact absurd (congrArg Fin.val h) (by decide)
  · exact absurd (congrArg Fin.val (Set.mem_singleton_iff.mp h)) (by decide)

/-- Reaction `2` lies outside `bufferingCounterexampleSubnetwork.Eγ`. -/
private theorem two_notMem_ceEγ :
    ((2 : Fin 3) : bufferingCounterexampleCRN.E) ∉ bufferingCounterexampleSubnetwork.Eγ :=
  two_notMem_ceVγ

/-- Explicit $3 \times 3$ stoichiometry matrix of `bufferingCounterexampleCRN`, defined via
`Matrix.of`. -/
def bufferingCounterexampleStoichMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 3) (j : Fin 3) ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1
    | _, _ => 0

/-- Explicit $3 \times 3$ stoichiometry matrix of `bufferingCounterexampleCRN`. -/
theorem bufferingCounterexampleCRN_stoichMatrix_eq :
    bufferingCounterexampleCRN.stoichMatrix = bufferingCounterexampleStoichMatrix := by
  ext (i : Fin 3) (j : Fin 3)
  change bufferingCounterexampleTarget (some j) i - bufferingCounterexampleSource (some j) i =
    bufferingCounterexampleStoichMatrix i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bufferingCounterexampleSource, bufferingCounterexampleTarget,
      bufferingCounterexampleStoichMatrix, Pi.single_apply]

/-- `bufferingCounterexampleCRN` is monomolecular and has no degenerate non-basepoint reactions. -/
theorem isMonomolecular_bufferingCounterexampleCRN :
    bufferingCounterexampleCRN.IsMonomolecular ∧
      ∀ e : bufferingCounterexampleCRN.E, ¬ bufferingCounterexampleCRN.IsDegenerate (some e) := by
  have hd : ∀ i : Fin 3, CRN.IsAtMostDirac (Pi.single i (1 : ℝ)) := CRN.isAtMostDirac_single
  refine ⟨fun (e : Fin 3) ↦ ?_, fun (e : Fin 3) hdeg ↦ ?_⟩
  · fin_cases e
    · exact ⟨hd 0, hd 2⟩
    · exact ⟨CRN.isAtMostDirac_zero _, hd 0⟩
    · exact ⟨CRN.isAtMostDirac_zero _, hd 1⟩
  · have hst := CRN.stoichMatrix_eq_zero_of_isDegenerate hdeg
    fin_cases e
    · have h0 := hst (2 : Fin 3)
      change bufferingCounterexampleTarget (some 0) 2 -
        bufferingCounterexampleSource (some 0) 2 = 0 at h0
      norm_num [bufferingCounterexampleSource, bufferingCounterexampleTarget, Pi.single_apply] at h0
    · have h0 := hst (0 : Fin 3)
      change bufferingCounterexampleTarget (some 1) 0 -
        bufferingCounterexampleSource (some 1) 0 = 0 at h0
      norm_num [bufferingCounterexampleSource, bufferingCounterexampleTarget, Pi.single_apply] at h0
    · have h0 := hst (1 : Fin 3)
      change bufferingCounterexampleTarget (some 2) 1 -
        bufferingCounterexampleSource (some 2) 1 = 0 at h0
      norm_num [bufferingCounterexampleSource, bufferingCounterexampleTarget, Pi.single_apply] at h0

/-- `bufferingCounterexampleSubnetwork` is output-complete. -/
theorem isOutputComplete_bufferingCounterexampleSubnetwork :
    bufferingCounterexampleSubnetwork.IsOutputComplete := by
  intro (e : Fin 3) he _ _; fin_cases e
  · exact absurd (Or.inl rfl) he
  · exact absurd (Or.inr rfl) he
  · rfl

/-- `bufferingCounterexampleCRN.stoichFunLin` is bijective ($\det S = 1$). -/
theorem bijective_bufferingCounterexampleCRN_stoichFunLin :
    Function.Bijective bufferingCounterexampleCRN.stoichFunLin := by
  have heval : ∀ (r : bufferingCounterexampleCRN.E → ℝ) (v : Fin 3),
      bufferingCounterexampleCRN.stoichFunLin r v =
        match v with
        | 0 => -r (0 : Fin 3) + r (1 : Fin 3)
        | 1 => r (2 : Fin 3)
        | 2 => r (0 : Fin 3) := fun r v ↦ by
    have huniv : bufferingCounterexampleCRN.stoichFunLin r v =
        ∑ a : Fin 3, bufferingCounterexampleCRN.stoichMatrix v a * r a := by
      change ∑ a : bufferingCounterexampleCRN.E,
          bufferingCounterexampleCRN.stoichMatrix v a * r a = _
      exact Finset.sum_equiv (Equiv.refl (Fin 3))
        (fun _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩) (fun _ _ ↦ rfl)
    rw [huniv, bufferingCounterexampleCRN_stoichMatrix_eq, Fin.sum_univ_three]
    fin_cases v
    · change (-1 : ℝ) * r (0 : Fin 3) + 1 * r (1 : Fin 3) + 0 * r (2 : Fin 3) =
        -r (0 : Fin 3) + r (1 : Fin 3); ring
    · change (0 : ℝ) * r (0 : Fin 3) + 0 * r (1 : Fin 3) + 1 * r (2 : Fin 3) = r (2 : Fin 3); ring
    · change (1 : ℝ) * r (0 : Fin 3) + 0 * r (1 : Fin 3) + 0 * r (2 : Fin 3) = r (0 : Fin 3); ring
  refine ⟨fun r₁ r₂ hr ↦ ?_, fun y ↦ ?_⟩
  · have h0 := (heval r₁ 0).symm.trans ((congrFun hr (0 : Fin 3)).trans (heval r₂ 0))
    have h1 := (heval r₁ 1).symm.trans ((congrFun hr (1 : Fin 3)).trans (heval r₂ 1))
    have h2 := (heval r₁ 2).symm.trans ((congrFun hr (2 : Fin 3)).trans (heval r₂ 2))
    dsimp only at h0 h1 h2; have hr1 : r₁ (1 : Fin 3) = r₂ (1 : Fin 3) := by linarith
    ext (a : Fin 3); fin_cases a
    · exact h2
    · exact hr1
    · exact h1
  · let r : bufferingCounterexampleCRN.E → ℝ := fun (i : Fin 3) ↦
      match i with
      | 0 => y (2 : Fin 3)
      | 1 => y (0 : Fin 3) + y (2 : Fin 3)
      | 2 => y (1 : Fin 3)
    refine ⟨r, funext fun (v : Fin 3) ↦ ?_⟩; rw [heval r v]; fin_cases v
    · change -y (2 : Fin 3) + (y (0 : Fin 3) + y (2 : Fin 3)) = y (0 : Fin 3); ring
    · rfl
    · rfl

/-- `bufferingCounterexampleCRN.stoichLin` is bijective. -/
theorem bijective_bufferingCounterexampleCRN_stoichLin :
    Function.Bijective bufferingCounterexampleCRN.stoichLin := by
  rw [← CRN.stoichFunLin_comp_chain1EquivFun]
  exact bijective_bufferingCounterexampleCRN_stoichFunLin.comp
    bufferingCounterexampleCRN.chain1EquivFun.bijective

/-- Explicit equivalence `Fin 2 ≃ ↑bufferingCounterexampleSubnetwork.Vγ`. -/
private def fin2EquivCeVγ : Fin 2 ≃ ↑bufferingCounterexampleSubnetwork.Vγ where
  toFun
    | 0 => ⟨(0 : Fin 3), Or.inl rfl⟩
    | 1 => ⟨(1 : Fin 3), Or.inr rfl⟩
  invFun x := if (x.1 : Fin 3).val = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv := fun ⟨(x : Fin 3), hx⟩ ↦ by
    fin_cases x <;> first | rfl | exact absurd hx two_notMem_ceVγ

/-- Explicit equivalence `Fin 2 ≃ ↑bufferingCounterexampleSubnetwork.Eγ`. -/
private def fin2EquivCeEγ : Fin 2 ≃ ↑bufferingCounterexampleSubnetwork.Eγ := fin2EquivCeVγ

/-- Explicit equivalence `Fin 1 ≃ ↑bufferingCounterexampleSubnetwork.Eγᶜ`. -/
private def fin1EquivCeEγCompl : Fin 1 ≃ ↑bufferingCounterexampleSubnetwork.Eγᶜ where
  toFun _ := ⟨(2 : Fin 3), two_notMem_ceEγ⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv := fun ⟨(x : Fin 3), hx⟩ ↦ by
    fin_cases x
    · exact absurd (Or.inl rfl) hx
    · exact absurd (Or.inr rfl) hx
    · rfl

/-- Sum over `↑bufferingCounterexampleSubnetwork.Vγ`. -/
private theorem sum_ceVγ {inst : Fintype ↑bufferingCounterexampleSubnetwork.Vγ}
    (g : ↑bufferingCounterexampleSubnetwork.Vγ → ℝ) :
    @Finset.sum _ ℝ _ (@Finset.univ _ inst) g = g (fin2EquivCeVγ 0) + g (fin2EquivCeVγ 1) := by
  let _ := inst; rw [← fin2EquivCeVγ.sum_comp, Fin.sum_univ_two]

/-- Sum over `↑bufferingCounterexampleSubnetwork.Eγ`. -/
private theorem sum_ceEγ {inst : Fintype ↑bufferingCounterexampleSubnetwork.Eγ}
    (g : ↑bufferingCounterexampleSubnetwork.Eγ → ℝ) :
    @Finset.sum _ ℝ _ (@Finset.univ _ inst) g = g (fin2EquivCeEγ 0) + g (fin2EquivCeEγ 1) := by
  let _ := inst; rw [← fin2EquivCeEγ.sum_comp, Fin.sum_univ_two]

/-- Sum over `↑bufferingCounterexampleSubnetwork.Eγᶜ`. -/
private theorem sum_ceEγCompl {inst : Fintype ↑bufferingCounterexampleSubnetwork.Eγᶜ}
    (g : ↑bufferingCounterexampleSubnetwork.Eγᶜ → ℝ) :
    @Finset.sum _ ℝ _ (@Finset.univ _ inst) g = g (fin1EquivCeEγCompl 0) := by
  let _ := inst; rw [← fin1EquivCeEγCompl.sum_comp, Fin.sum_univ_one]

/-- `bufferingCounterexampleSubnetwork` has buffering index $\lambda(\gamma) = 0$. -/
theorem bufferingCounterexample_bufferingIndex_eq_zero :
    bufferingIndex bufferingCounterexampleCRN bufferingCounterexampleSubnetwork = 0 := by
  have hcardV := (Nat.card_congr fin2EquivCeVγ.symm).trans (Nat.card_fin 2)
  have hcardE := (Nat.card_congr fin2EquivCeEγ.symm).trans (Nat.card_fin 2)
  have hsupp : supportedKer bufferingCounterexampleCRN bufferingCounterexampleSubnetwork = ⊥ := by
    rw [eq_bot_iff]; intro r hr
    exact bijective_bufferingCounterexampleCRN_stoichFunLin.1
      (hr.1.trans (map_zero bufferingCounterexampleCRN.stoichFunLin).symm)
  rw [bufferingIndex_def, hcardV, hcardE, hsupp,
    projectedCoker_eq_bot_of_surjective _ _ bijective_bufferingCounterexampleCRN_stoichFunLin.2]
  simp

/-- Nonzero vector $(1, 1)$ in $\ker(a_{11})$ on `bufferingCounterexampleCRN`. -/
private theorem bufferingCounterexample_ones_mem_ker_block₁₁ :
    (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ∈ LinearMap.ker
      (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) := by
  classical
  rw [LinearMap.mem_ker]
  ext ⟨v : Fin 3, hv⟩
  rw [subnetworkBlock₁₁_apply_sum, sum_ceEγ]
  change bufferingCounterexampleCRN.stoichMatrix v (0 : Fin 3) * 1 +
    bufferingCounterexampleCRN.stoichMatrix v (1 : Fin 3) * 1 = 0
  rw [bufferingCounterexampleCRN_stoichMatrix_eq]; fin_cases v
  · norm_num [bufferingCounterexampleStoichMatrix]
  · norm_num [bufferingCounterexampleStoichMatrix]
  · exact absurd hv two_notMem_ceVγ

/-- `bufferingCounterexampleCRN` violates $\ker(a_{11}) \le \ker(a_{21})$. -/
theorem bufferingCounterexample_not_ker_le :
    ¬ (LinearMap.ker
        (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) ≤
      LinearMap.ker
        (subnetworkBlock₂₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)) := by
  classical
  intro hle
  have hu21 := LinearMap.mem_ker.mp (hle bufferingCounterexample_ones_mem_ker_block₁₁)
  have hval := congrFun (congrArg WithLp.ofLp hu21) ⟨(2 : Fin 3), two_notMem_ceVγ⟩
  rw [subnetworkBlock₂₁_apply_sum, sum_ceEγ] at hval
  change bufferingCounterexampleCRN.stoichMatrix (2 : Fin 3) (0 : Fin 3) * 1 +
    bufferingCounterexampleCRN.stoichMatrix (2 : Fin 3) (1 : Fin 3) * 1 = 0 at hval
  rw [bufferingCounterexampleCRN_stoichMatrix_eq] at hval
  norm_num [bufferingCounterexampleStoichMatrix] at hval

/-- `bufferingCounterexampleCRN` violates $\mathrm{range}(a_{12}) \le \mathrm{range}(a_{11})$. -/
theorem bufferingCounterexample_not_range_le :
    ¬ (LinearMap.range
        (subnetworkBlock₁₂ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) ≤
      LinearMap.range
        (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)) := by
  classical
  intro hle
  obtain ⟨x, hx⟩ := hle ⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ), rfl⟩
  have hv1 := congrFun (congrArg WithLp.ofLp hx) (fin2EquivCeVγ 1)
  rw [subnetworkBlock₁₁_apply_sum, subnetworkBlock₁₂_apply_sum, sum_ceEγ, sum_ceEγCompl] at hv1
  change bufferingCounterexampleCRN.stoichMatrix (1 : Fin 3) (0 : Fin 3) * _ +
    bufferingCounterexampleCRN.stoichMatrix (1 : Fin 3) (1 : Fin 3) * _ =
    bufferingCounterexampleCRN.stoichMatrix (1 : Fin 3) (2 : Fin 3) * 1 at hv1
  rw [bufferingCounterexampleCRN_stoichMatrix_eq] at hv1
  simp [bufferingCounterexampleStoichMatrix] at hv1

/-- On `bufferingCounterexampleCRN`, `subnetworkSchurComplement` vanishes identically. -/
theorem bufferingCounterexample_schurComplement_eq_zero :
    subnetworkSchurComplement bufferingCounterexampleCRN bufferingCounterexampleSubnetwork = 0 := by
  classical
  rw [subnetworkSchurComplement_eq_moorePenrose]
  let a₁₁ := subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork
  let a₁₂ := subnetworkBlock₁₂ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork
  let a₂₁ := subnetworkBlock₂₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork
  let a₂₂ := subnetworkBlock₂₂ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork
  have hP := a₁₁.isMoorePenroseInverse_moorePenroseInverse
  ext w v; rw [moorePenroseSchurComplement_apply]
  let y := a₁₂ w; let u := a₁₁ (a₁₁.moorePenroseInverse y)
  have hu1 : u.ofLp (fin2EquivCeVγ 1) = 0 := by
    rw [subnetworkBlock₁₁_apply_sum, sum_ceEγ]
    change bufferingCounterexampleCRN.stoichMatrix (1 : Fin 3) (0 : Fin 3) * _ +
      bufferingCounterexampleCRN.stoichMatrix (1 : Fin 3) (1 : Fin 3) * _ = 0
    rw [bufferingCounterexampleCRN_stoichMatrix_eq]; simp [bufferingCounterexampleStoichMatrix]
  have hy0 : y.ofLp (fin2EquivCeVγ 0) = 0 := by
    rw [subnetworkBlock₁₂_apply_sum, sum_ceEγCompl]
    change bufferingCounterexampleCRN.stoichMatrix (0 : Fin 3) (2 : Fin 3) * _ = 0
    rw [bufferingCounterexampleCRN_stoichMatrix_eq]; simp [bufferingCounterexampleStoichMatrix]
  have huy : inner ℝ u y = 0 := by
    rw [PiLp.inner_apply, sum_ceVγ]
    change y.ofLp (fin2EquivCeVγ 0) * u.ofLp (fin2EquivCeVγ 0) +
      y.ofLp (fin2EquivCeVγ 1) * u.ofLp (fin2EquivCeVγ 1) = 0
    rw [hy0, hu1]; ring
  have huu : inner ℝ u u = 0 := by
    have hsym : inner ℝ ((a₁₁ ∘ₗ a₁₁.moorePenroseInverse) u) y =
        inner ℝ u ((a₁₁ ∘ₗ a₁₁.moorePenroseInverse) y) := hP.isSymmetric_comp u y
    change inner ℝ (a₁₁ (a₁₁.moorePenroseInverse u)) y = inner ℝ u u at hsym
    rw [hP.apply_apply_apply (a₁₁.moorePenroseInverse y)] at hsym
    exact hsym.symm.trans huy
  have hmp0 : a₁₁.moorePenroseInverse y = 0 := by
    rw [← hP.apply_apply_apply' y]; change a₁₁.moorePenroseInverse u = 0
    rw [inner_self_eq_zero.mp huu, map_zero]
  have ha₂₂ : (a₂₂ w).ofLp v = 0 := by
    rw [subnetworkBlock₂₂_apply_sum, sum_ceEγCompl]
    rcases v with ⟨v : Fin 3, hv⟩; fin_cases v
    · exact absurd (Or.inl rfl) hv
    · exact absurd (Or.inr rfl) hv
    · change bufferingCounterexampleCRN.stoichMatrix (2 : Fin 3) (2 : Fin 3) * _ = 0
      rw [bufferingCounterexampleCRN_stoichMatrix_eq]; simp [bufferingCounterexampleStoichMatrix]
  change (a₂₂ w).ofLp v - (a₂₁ (a₁₁.moorePenroseInverse y)).ofLp v = 0
  rw [ha₂₂, hmp0, map_zero]; simp

/-- The kernel of `subnetworkSchurComplement` on `bufferingCounterexampleCRN` has dimension $1$. -/
theorem bufferingCounterexample_finrank_ker_schur_eq_one :
    Module.finrank ℝ (LinearMap.ker
      (subnetworkSchurComplement bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)) =
      1 := by
  classical
  rw [bufferingCounterexample_schurComplement_eq_zero, LinearMap.ker_zero, finrank_top,
    (WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi, Fintype.card_eq_nat_card]
  exact (Nat.card_congr fin1EquivCeEγCompl.symm).trans (Nat.card_fin 1)

/-- Counterexample to `thm:Cat_Schur` without block compatibility on
`bufferingCounterexampleCRN`. -/
theorem bufferingCounterexample_isEmpty_stoichArrowIso :
    IsEmpty (stoichArrowFunctor.obj bufferingCounterexampleCRN ≅ arrowDirectSum
      (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)
      (subnetworkSchurComplement bufferingCounterexampleCRN
        bufferingCounterexampleSubnetwork)) := by
  refine ⟨fun iso ↦ ?_⟩
  let h1Iso := (arrowH1Functor.mapIso iso).toLinearEquiv
  let z : LinearMap.ker (LinearMap.prodMap
      (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)
      (subnetworkSchurComplement bufferingCounterexampleCRN bufferingCounterexampleSubnetwork)) :=
    ⟨(0, WithLp.toLp 2 fun _ ↦ 1), by
      rw [LinearMap.mem_ker, LinearMap.prodMap_apply, map_zero,
        bufferingCounterexample_schurComplement_eq_zero, LinearMap.zero_apply, Prod.mk_zero_zero]⟩
  have hz_ne : z ≠ 0 := fun hz ↦ one_ne_zero <|
    congrFun (congrArg WithLp.ofLp (congrArg (fun p ↦ p.1.2) hz)) (fin1EquivCeEγCompl 0)
  have hc : h1Iso.symm z = 0 := Subtype.ext <| bijective_bufferingCounterexampleCRN_stoichLin.1
    ((LinearMap.mem_ker.mp (h1Iso.symm z).2).trans (map_zero _).symm)
  exact hz_ne (h1Iso.symm.injective (hc.trans (map_zero h1Iso.symm).symm))

/-- Counterexample to the kernel quotient isomorphism of `thm:reduction` without block
compatibility on `bufferingCounterexampleCRN`. -/
theorem bufferingCounterexample_isEmpty_kerQuotEquiv :
    (∀ K : Submodule ℝ (LinearMap.ker bufferingCounterexampleCRN.stoichLin),
      IsEmpty ((LinearMap.ker bufferingCounterexampleCRN.stoichLin ⧸ K) ≃ₗ[ℝ]
        LinearMap.ker (subnetworkSchurComplement
          bufferingCounterexampleCRN bufferingCounterexampleSubnetwork))) ∧
    ¬ ∃ f : LinearMap.ker
          (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) →ₗ[ℝ]
        LinearMap.ker bufferingCounterexampleCRN.stoichLin, Function.Injective f := by
  have hsub : Subsingleton (LinearMap.ker bufferingCounterexampleCRN.stoichLin) :=
    ⟨fun x y ↦ Subtype.ext <| bijective_bufferingCounterexampleCRN_stoichLin.1
      ((LinearMap.mem_ker.mp x.2).trans (LinearMap.mem_ker.mp y.2).symm)⟩
  refine ⟨fun K ↦ ⟨fun eqv ↦ ?_⟩, ?_⟩
  · let w : LinearMap.ker (subnetworkSchurComplement
        bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) :=
      ⟨WithLp.toLp 2 fun _ ↦ 1, by
        rw [LinearMap.mem_ker, bufferingCounterexample_schurComplement_eq_zero,
          LinearMap.zero_apply]⟩
    have hw_ne : w ≠ 0 := fun hw ↦ one_ne_zero <|
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hw)) (fin1EquivCeEγCompl 0)
    exact hw_ne (eqv.symm.injective ((Subsingleton.elim (eqv.symm w) 0).trans (map_zero _).symm))
  · rintro ⟨f, hf⟩
    let u : LinearMap.ker
        (subnetworkBlock₁₁ bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) :=
      ⟨WithLp.toLp 2 fun _ ↦ 1, bufferingCounterexample_ones_mem_ker_block₁₁⟩
    have hu_ne : u ≠ 0 := fun hu ↦ one_ne_zero <|
      congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hu)) (fin2EquivCeEγ 0)
    exact hu_ne (hf (Subsingleton.elim (f u) (f 0)))

/-- Counterexample to the cokernel quotient isomorphism of `thm:reduction` without block
compatibility on `bufferingCounterexampleCRN`: $\mathrm{coker}\, S_\Gamma = 0$, whereas
$\mathrm{coker}\,\sigma$ is nontrivial (dimension $1$). -/
theorem bufferingCounterexample_isEmpty_cokerQuotEquiv :
    ∀ K : Submodule ℝ ((bufferingCounterexampleCRN.V → ℝ) ⧸
        LinearMap.range bufferingCounterexampleCRN.stoichLin),
      IsEmpty ((((bufferingCounterexampleCRN.V → ℝ) ⧸
          LinearMap.range bufferingCounterexampleCRN.stoichLin) ⧸ K) ≃ₗ[ℝ]
        (C₀ext bufferingCounterexampleCRN bufferingCounterexampleSubnetwork ⧸
          LinearMap.range (subnetworkSchurComplement
            bufferingCounterexampleCRN bufferingCounterexampleSubnetwork))) := by
  intro K
  have hrange_top : LinearMap.range bufferingCounterexampleCRN.stoichLin = ⊤ :=
    LinearMap.range_eq_top.mpr bijective_bufferingCounterexampleCRN_stoichLin.2
  have hsub : Subsingleton (((bufferingCounterexampleCRN.V → ℝ) ⧸
      LinearMap.range bufferingCounterexampleCRN.stoichLin) ⧸ K) := by
    refine ⟨fun x y ↦ Submodule.Quotient.induction_on K x fun x₀ ↦
      Submodule.Quotient.induction_on K y fun y₀ ↦ ?_⟩
    have hx₀ : x₀ = 0 := Submodule.Quotient.induction_on _ x₀ fun _ ↦ by
      rw [Submodule.Quotient.mk_eq_zero, hrange_top]; exact Submodule.mem_top
    have hy₀ : y₀ = 0 := Submodule.Quotient.induction_on _ y₀ fun _ ↦ by
      rw [Submodule.Quotient.mk_eq_zero, hrange_top]; exact Submodule.mem_top
    rw [hx₀, hy₀]
  refine ⟨fun eqv ↦ ?_⟩
  let q : C₀ext bufferingCounterexampleCRN bufferingCounterexampleSubnetwork ⧸
      LinearMap.range (subnetworkSchurComplement
        bufferingCounterexampleCRN bufferingCounterexampleSubnetwork) :=
    Submodule.Quotient.mk (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
  have hq_ne : q ≠ 0 := by
    intro hq
    rw [Submodule.Quotient.mk_eq_zero, bufferingCounterexample_schurComplement_eq_zero,
      LinearMap.range_zero, Submodule.mem_bot] at hq
    exact one_ne_zero (congrFun (congrArg WithLp.ofLp hq) ⟨(2 : Fin 3), two_notMem_ceVγ⟩)
  exact hq_ne (eqv.symm.injective ((Subsingleton.elim (eqv.symm q) 0).trans (map_zero _).symm))

end Papers.arxiv_2604_04919
