module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17883.SpinAlgebra

/-!
# Ferromagnetic Ground States and Two-Site Spin-Raising Actions

This module proves the configuration-basis spin actions, vacuum identities (`S^3_x Ω = -S Ω`,
`S^-_x Ω = 0`, `H_Λ Ω = 0`), total-spin conservation `[H_Λ, S^+] = 0`, the `(2S|Λ| + 1)`-fold
ground-state degeneracy (`H_Λ (S^+)^n Ω = 0` and `(S^+)^n Ω ≠ 0` for `0 ≤ n ≤ 2S|Λ|`), and the
two-site spin-raising vacuum overlap identities used by both two-magnon and one-body reductions.

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`, Section 1.2
  (lines 213–228) and Section 2 (`\eqref{eq:spinscalarproduct}`).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Vacuum Identities, `[H_Λ, S^+] = 0`, and Ground-State Degeneracy -/

section GroundStates

/-- Action of `S^3_x` on `|σ⟩`: `S^3_x |σ⟩ = m_x |σ⟩`. -/
theorem spinThreeAt_configKet {d L twoS : ℕ} [NeZero L] (x : Site d L)
    (σ : Site d L → Fin (twoS + 1)) :
    spinThreeAt d L twoS x (configKet σ) = (spinMag twoS (σ x) : ℂ) • configKet σ := by
  rw [spinThreeAt_def, spinSiteOp_configKet, Finset.sum_eq_single (σ x)]
  · simp [siteSpinThreeMatrix_apply]
  · intro u _ hu
    simp [siteSpinThreeMatrix_apply, hu]
  · simp

/-- Action of `S^+_x` on `|σ⟩`. -/
theorem spinPlusAt_configKet {d L twoS : ℕ} [NeZero L] (x : Site d L)
    (σ : Site d L → Fin (twoS + 1)) :
    spinPlusAt d L twoS x (configKet σ) =
      if h : (σ x).1 < twoS then
        (Real.sqrt (((twoS - (σ x).1 : ℕ) : ℝ) * (((σ x).1 + 1 : ℕ) : ℝ)) : ℂ) •
          configKet (Function.update σ x ⟨(σ x).1 + 1, by omega⟩)
      else 0 := by
  rw [spinPlusAt_def, spinSiteOp_configKet]
  by_cases hlt : (σ x).1 < twoS
  · simp only [hlt, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨(σ x).1 + 1, by omega⟩]
    · simp [siteSpinPlusMatrix_apply]
    · intro u _ hu
      have hu' : u.1 ≠ (σ x).1 + 1 := fun h ↦ hu (Fin.ext h)
      simp [siteSpinPlusMatrix_apply, hu']
    · simp
  · simp only [hlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : u.1 ≠ (σ x).1 + 1 := by omega
    simp [siteSpinPlusMatrix_apply, hne]

/-- Action of `S^-_x` on `|σ⟩`. -/
theorem spinMinusAt_configKet {d L twoS : ℕ} [NeZero L] (x : Site d L)
    (σ : Site d L → Fin (twoS + 1)) :
    spinMinusAt d L twoS x (configKet σ) =
      if h : 0 < (σ x).1 then
        (Real.sqrt (((twoS - ((σ x).1 - 1) : ℕ) : ℝ) * (((σ x).1 : ℕ) : ℝ)) : ℂ) •
          configKet (Function.update σ x ⟨(σ x).1 - 1, by omega⟩)
      else 0 := by
  rw [spinMinusAt_def, spinSiteOp_configKet]
  by_cases hpos : 0 < (σ x).1
  · simp only [hpos, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨(σ x).1 - 1, by omega⟩]
    · have h1 : (σ x).1 = (σ x).1 - 1 + 1 := by omega
      simp [siteSpinMinusMatrix_apply, h1.symm]
    · intro u _ hu
      have hne : (σ x).1 ≠ u.1 + 1 := fun h ↦ hu (Fin.ext (show u.1 = (σ x).1 - 1 by omega))
      simp [siteSpinMinusMatrix_apply, hne]
    · simp
  · simp only [hpos, ↓reduceDIte]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : (σ x).1 ≠ u.1 + 1 := by omega
    simp [siteSpinMinusMatrix_apply, hne]

/-- All-spins-down property: `S^3_x Ω = -S Ω`. -/
theorem spinThreeAt_vacuum (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinThreeAt d L twoS x (vacuumState d L twoS) = -(spinVal twoS : ℂ) • vacuumState d L twoS := by
  rw [vacuumState_def, spinThreeAt_configKet]
  simp [neg_smul]

/-- Vacuum annihilation property: `S^-_x Ω = 0`. -/
theorem spinMinusAt_vacuum (d L twoS : ℕ) [NeZero L] (x : Site d L) :
    spinMinusAt d L twoS x (vacuumState d L twoS) = 0 := by
  rw [vacuumState_def, spinMinusAt_configKet]
  simp

/-- Every bond vanishes on the ferromagnetic vacuum. -/
theorem heisenbergBondPMOp_vacuum (d L twoS : ℕ) [NeZero L] {x y : Site d L} (hxy : x ≠ y) :
    heisenbergBondPMOp d L twoS x y (vacuumState d L twoS) = 0 := by
  rw [heisenbergBondPMOp_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, add_apply,
    ContinuousLinearMap.comp_apply, spinMinusAt_vacuum, map_zero, zero_add]
  have hpm : (spinMinusAt d L twoS x) ((spinPlusAt d L twoS y) (vacuumState d L twoS)) = 0 := by
    change ((spinMinusAt d L twoS x).comp (spinPlusAt d L twoS y)) (vacuumState d L twoS) = 0
    rw [spinMinusAt_def, spinPlusAt_def, spinSiteOp_commute _ _ hxy]
    change (spinSiteOp (siteSpinPlusMatrix twoS) y)
      ((spinSiteOp (siteSpinMinusMatrix twoS) x) (vacuumState d L twoS)) = 0
    rw [← spinMinusAt_def, spinMinusAt_vacuum, map_zero]
  rw [hpm, smul_zero, zero_add, spinThreeAt_vacuum, map_smul, spinThreeAt_vacuum]
  simp only [smul_smul]
  rw [sub_eq_zero]
  congr 2
  ring

/-- `Ω` is a zero-energy ground state of `H_Λ`: `H_Λ Ω = 0`. -/
theorem heisenbergHam_vacuum (d L twoS : ℕ) [NeZero L] :
    heisenbergHam d L twoS (vacuumState d L twoS) = 0 := by
  classical
  rw [heisenbergHam_eq_heisenbergHamPM, heisenbergHamPM_def, sum_apply]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := (latticeGraph d L).ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    exact heisenbergBondPMOp_vacuum d L twoS hxy

/-- Fundamental bond commutator `[H_{xy}, S^+_x] = S^3_x S^+_y - S^+_x S^3_y` for `x ≠ y`. -/
theorem comm_heisenbergBondPMOp_spinPlusAt {d L twoS : ℕ} [NeZero L]
    {x y : Site d L} (hxy : x ≠ y) :
    (heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS x) -
      (spinPlusAt d L twoS x).comp (heisenbergBondPMOp d L twoS x y) =
      (spinThreeAt d L twoS x).comp (spinPlusAt d L twoS y) -
        (spinPlusAt d L twoS x).comp (spinThreeAt d L twoS y) := by
  let Spx := spinPlusAt d L twoS x
  let Spy := spinPlusAt d L twoS y
  let Smx := spinMinusAt d L twoS x
  let Smy := spinMinusAt d L twoS y
  let S3x := spinThreeAt d L twoS x
  let S3y := spinThreeAt d L twoS y
  have hcm_x : Smx * Spx = Spx * Smx - (2 : ℂ) • S3x := by
    have h := comm_spinMinusAt_spinPlusAt (d := d) (L := L) (twoS := twoS) x x
    simp only [↓reduceIte] at h
    have h' : Smx * Spx - Spx * Smx = (-2 : ℂ) • S3x := h
    calc Smx * Spx = Spx * Smx + (-2 : ℂ) • S3x := eq_add_of_sub_eq' h'
      _ = Spx * Smx - (2 : ℂ) • S3x := by rw [sub_eq_add_neg, ← neg_smul]
  have hcm_3x : S3x * Spx = Spx * S3x + Spx := by
    have h := comm_spinThreeAt_spinPlusAt (d := d) (L := L) (twoS := twoS) x x
    simp only [↓reduceIte] at h
    exact eq_add_of_sub_eq' h
  have hpxy : Spy * Spx = Spx * Spy := (spinPlusAt_commute x y).symm
  have hmy_px : Smy * Spx = Spx * Smy := by
    change Smy.comp Spx = Spx.comp Smy
    simpa [Spx, Smy, spinPlusAt_def, spinMinusAt_def] using spinSiteOp_commute _ _ hxy.symm
  have h3y_px : S3y * Spx = Spx * S3y := by
    change S3y.comp Spx = Spx.comp S3y
    simpa [Spx, S3y, spinPlusAt_def, spinThreeAt_def] using spinSiteOp_commute _ _ hxy.symm
  rw [heisenbergBondPMOp_def]
  change ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
    ((2 : ℂ)⁻¹ • (Spx * Smy + Smx * Spy) + S3x * S3y)) * Spx -
    Spx * ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
    ((2 : ℂ)⁻¹ • (Spx * Smy + Smx * Spy) + S3x * S3y)) = S3x * Spy - Spx * S3y
  have h1 : (Spx * Smy + Smx * Spy) * Spx - Spx * (Spx * Smy + Smx * Spy) =
      (-2 : ℂ) • (S3x * Spy) := by
    calc (Spx * Smy + Smx * Spy) * Spx - Spx * (Spx * Smy + Smx * Spy)
      _ = Spx * (Smy * Spx) + Smx * (Spy * Spx) - Spx * Spx * Smy - Spx * Smx * Spy := by
            noncomm_ring
      _ = Spx * (Spx * Smy) + (Smx * Spx) * Spy - Spx * Spx * Smy - Spx * Smx * Spy := by
            rw [hmy_px, hpxy, ← mul_assoc Smx Spx Spy]
      _ = (Spx * Smx - (2 : ℂ) • S3x) * Spy - Spx * Smx * Spy := by
            rw [hcm_x]; noncomm_ring
      _ = (-2 : ℂ) • (S3x * Spy) := by
            rw [sub_mul, smul_mul_assoc, neg_smul]; noncomm_ring
  have h2 : (S3x * S3y) * Spx - Spx * (S3x * S3y) = Spx * S3y := by
    calc (S3x * S3y) * Spx - Spx * (S3x * S3y)
      _ = S3x * (S3y * Spx) - Spx * S3x * S3y := by noncomm_ring
      _ = (S3x * Spx - Spx * S3x) * S3y := by rw [h3y_px]; noncomm_ring
      _ = Spx * S3y := by rw [hcm_3x]; noncomm_ring
  calc ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
        ((2 : ℂ)⁻¹ • (Spx * Smy + Smx * Spy) + S3x * S3y)) * Spx -
      Spx * ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
        ((2 : ℂ)⁻¹ • (Spx * Smy + Smx * Spy) + S3x * S3y))
    _ = -((2 : ℂ)⁻¹ • ((Spx * Smy + Smx * Spy) * Spx - Spx * (Spx * Smy + Smx * Spy))) -
          ((S3x * S3y) * Spx - Spx * (S3x * S3y)) := by
          simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one, smul_sub]
          abel
    _ = -((2 : ℂ)⁻¹ • ((-2 : ℂ) • (S3x * Spy))) - Spx * S3y := by rw [h1, h2]
    _ = S3x * Spy - Spx * S3y := by
          rw [smul_smul]
          norm_num

private theorem comm_heisenbergBondPMOp_sum_spinPlus {d L twoS : ℕ} [NeZero L]
    {x y : Site d L} (hxy : x ≠ y) :
    (heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS x + spinPlusAt d L twoS y) =
      (spinPlusAt d L twoS x + spinPlusAt d L twoS y).comp (heisenbergBondPMOp d L twoS x y) := by
  rw [← sub_eq_zero, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  have hx := comm_heisenbergBondPMOp_spinPlusAt (d := d) (L := L) (twoS := twoS) hxy
  have hy' := comm_heisenbergBondPMOp_spinPlusAt (d := d) (L := L) (twoS := twoS) hxy.symm
  rw [heisenbergBondPMOp_symm d L twoS hxy.symm] at hy'
  have h3px : (spinThreeAt d L twoS y).comp (spinPlusAt d L twoS x) =
      (spinPlusAt d L twoS x).comp (spinThreeAt d L twoS y) := by
    simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ hxy.symm
  have h3py : (spinPlusAt d L twoS y).comp (spinThreeAt d L twoS x) =
      (spinThreeAt d L twoS x).comp (spinPlusAt d L twoS y) := by
    simp only [spinThreeAt_def, spinPlusAt_def]; exact spinSiteOp_commute _ _ hxy.symm
  calc (heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS x) +
        (heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS y) -
        ((spinPlusAt d L twoS x).comp (heisenbergBondPMOp d L twoS x y) +
          (spinPlusAt d L twoS y).comp (heisenbergBondPMOp d L twoS x y))
    _ = ((heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS x) -
          (spinPlusAt d L twoS x).comp (heisenbergBondPMOp d L twoS x y)) +
          ((heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS y) -
            (spinPlusAt d L twoS y).comp (heisenbergBondPMOp d L twoS x y)) := by abel
    _ = ((spinThreeAt d L twoS x).comp (spinPlusAt d L twoS y) -
          (spinPlusAt d L twoS x).comp (spinThreeAt d L twoS y)) +
          ((spinThreeAt d L twoS y).comp (spinPlusAt d L twoS x) -
            (spinPlusAt d L twoS y).comp (spinThreeAt d L twoS x)) := by rw [hx, hy']
    _ = 0 := by rw [h3px, h3py]; abel

/-- Bond operator `heisenbergBondPMOp d L twoS x y` commutes with `spinPlusAt d L twoS z`
whenever `z ≠ x` and `z ≠ y`. -/
theorem comm_heisenbergBondPMOp_spinPlusAt_of_ne {d L twoS : ℕ} [NeZero L]
    {x y z : Site d L} (hzx : z ≠ x) (hzy : z ≠ y) :
    (heisenbergBondPMOp d L twoS x y).comp (spinPlusAt d L twoS z) =
      (spinPlusAt d L twoS z).comp (heisenbergBondPMOp d L twoS x y) := by
  let Spz := spinPlusAt d L twoS z
  have h1 : (spinPlusAt d L twoS x) * Spz = Spz * (spinPlusAt d L twoS x) :=
    spinPlusAt_commute x z
  have h2 : (spinPlusAt d L twoS y) * Spz = Spz * (spinPlusAt d L twoS y) :=
    spinPlusAt_commute y z
  have h3 : (spinMinusAt d L twoS x) * Spz = Spz * (spinMinusAt d L twoS x) := by
    change (spinMinusAt d L twoS x).comp Spz = Spz.comp (spinMinusAt d L twoS x)
    simpa [spinMinusAt_def, Spz, spinPlusAt_def] using spinSiteOp_commute _ _ hzx.symm
  have h4 : (spinMinusAt d L twoS y) * Spz = Spz * (spinMinusAt d L twoS y) := by
    change (spinMinusAt d L twoS y).comp Spz = Spz.comp (spinMinusAt d L twoS y)
    simpa [spinMinusAt_def, Spz, spinPlusAt_def] using spinSiteOp_commute _ _ hzy.symm
  have h5 : (spinThreeAt d L twoS x) * Spz = Spz * (spinThreeAt d L twoS x) := by
    change (spinThreeAt d L twoS x).comp Spz = Spz.comp (spinThreeAt d L twoS x)
    simpa [spinThreeAt_def, Spz, spinPlusAt_def] using spinSiteOp_commute _ _ hzx.symm
  have h6 : (spinThreeAt d L twoS y) * Spz = Spz * (spinThreeAt d L twoS y) := by
    change (spinThreeAt d L twoS y).comp Spz = Spz.comp (spinThreeAt d L twoS y)
    simpa [spinThreeAt_def, Spz, spinPlusAt_def] using spinSiteOp_commute _ _ hzy.symm
  rw [heisenbergBondPMOp_def]
  change ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
    ((2 : ℂ)⁻¹ • (spinPlusAt d L twoS x * spinMinusAt d L twoS y +
      spinMinusAt d L twoS x * spinPlusAt d L twoS y) +
      spinThreeAt d L twoS x * spinThreeAt d L twoS y)) * Spz =
    Spz * ((spinVal twoS ^ 2 : ℂ) • (1 : SpinChainSpace d L twoS →L[ℂ] _) -
    ((2 : ℂ)⁻¹ • (spinPlusAt d L twoS x * spinMinusAt d L twoS y +
      spinMinusAt d L twoS x * spinPlusAt d L twoS y) +
      spinThreeAt d L twoS x * spinThreeAt d L twoS y))
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [mul_assoc, h4, ← mul_assoc, h1, mul_assoc]
  rw [mul_assoc (spinMinusAt d L twoS x), h2, ← mul_assoc (spinMinusAt d L twoS x), h3, mul_assoc]
  rw [mul_assoc (spinThreeAt d L twoS x), h6, ← mul_assoc (spinThreeAt d L twoS x), h5, mul_assoc]

/-- `[H_Λ, S^+] = 0`: the Heisenberg Hamiltonian commutes with total spin raising. -/
theorem comm_heisenbergHam_totalSpinPlus (d L twoS : ℕ) [NeZero L] :
    (heisenbergHam d L twoS).comp (totalSpinPlus d L twoS) =
      (totalSpinPlus d L twoS).comp (heisenbergHam d L twoS) := by
  classical
  rw [heisenbergHam_eq_heisenbergHamPM, heisenbergHamPM_def, totalSpinPlus_def]
  change (∑ e ∈ (latticeGraph d L).edgeFinset, _) * (∑ x : Site d L, spinPlusAt d L twoS x) =
    (∑ x : Site d L, spinPlusAt d L twoS x) * (∑ e ∈ (latticeGraph d L).edgeFinset, _)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.lift_mk]
    have hxy : x ≠ y := (latticeGraph d L).ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    let S := (Finset.univ : Finset (Site d L)) \ {x, y}
    have hsum : (∑ z : Site d L, spinPlusAt d L twoS z) =
        (spinPlusAt d L twoS x + spinPlusAt d L twoS y) + ∑ z ∈ S, spinPlusAt d L twoS z := by
      have hdisj : Disjoint ({x, y} : Finset (Site d L)) S := disjoint_sdiff_self_right
      have hunion : ({x, y} : Finset (Site d L)) ∪ S = Finset.univ := by simp [S]
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hxy]
    rw [hsum, mul_add, add_mul,
      show _ * (spinPlusAt d L twoS x + spinPlusAt d L twoS y) =
          (spinPlusAt d L twoS x + spinPlusAt d L twoS y) * _ from
        comm_heisenbergBondPMOp_sum_spinPlus hxy]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hz' : z ≠ x ∧ z ≠ y := by simpa [S] using hz
    exact comm_heisenbergBondPMOp_spinPlusAt_of_ne hz'.1 hz'.2

/-- Every Dicke state `(S^+)^n Ω` is a zero-energy ground state of `H_Λ`. -/
theorem heisenbergHam_pow_totalSpinPlus_vacuum (d L twoS n : ℕ) [NeZero L] :
    heisenbergHam d L twoS (((totalSpinPlus d L twoS) ^ n) (vacuumState d L twoS)) = 0 := by
  induction n with
  | zero => simp [heisenbergHam_vacuum]
  | succ n ih =>
    rw [pow_succ']
    change (heisenbergHam d L twoS)
      (((totalSpinPlus d L twoS).comp (totalSpinPlus d L twoS ^ n)) (vacuumState d L twoS)) = 0
    have hcomm := congrArg (fun f ↦ f (((totalSpinPlus d L twoS) ^ n) (vacuumState d L twoS)))
      (comm_heisenbergHam_totalSpinPlus d L twoS)
    simp only [ContinuousLinearMap.comp_apply] at hcomm ⊢
    rw [hcomm, ih, map_zero]

private lemma spinPlusAt_apply_ofLp {d L twoS : ℕ} [NeZero L]
    (x : Site d L) (ψ : SpinChainSpace d L twoS) (σ : Site d L → Fin (twoS + 1)) :
    (spinPlusAt d L twoS x ψ).ofLp σ =
      if h : 0 < (σ x).1 then
        (Real.sqrt (((twoS - ((σ x).1 - 1) : ℕ) : ℝ) * ((σ x).1 : ℝ)) : ℂ) *
          ψ.ofLp (Function.update σ x ⟨(σ x).1 - 1, by omega⟩)
      else 0 := by
  rw [spinPlusAt_def, spinSiteOp_apply]
  by_cases hpos : 0 < (σ x).1
  · simp only [hpos, ↓reduceDIte]
    let a0 : Fin (twoS + 1) := ⟨(σ x).1 - 1, by omega⟩
    rw [Finset.sum_eq_single a0]
    · have h1 : (σ x).1 = a0.1 + 1 := by dsimp [a0]; omega
      simp [siteSpinPlusMatrix_apply, h1]
    · intro a _ ha
      have ha' : (σ x).1 ≠ a.1 + 1 := fun h ↦ ha (Fin.ext (by dsimp [a0]; omega))
      simp [siteSpinPlusMatrix_apply, ha']
    · simp
  · simp only [hpos, ↓reduceDIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : (σ x).1 ≠ a.1 + 1 := by omega
    simp [siteSpinPlusMatrix_apply, hne]

private lemma pow_totalSpinPlus_vacuum_nonneg_pos (d L twoS : ℕ) [NeZero L] (n : ℕ) :
    (∀ σ : Site d L → Fin (twoS + 1),
      (((totalSpinPlus d L twoS ^ n) (vacuumState d L twoS)).ofLp σ).im = 0 ∧
      0 ≤ (((totalSpinPlus d L twoS ^ n) (vacuumState d L twoS)).ofLp σ).re) ∧
    (∀ σ : Site d L → Fin (twoS + 1),
      (∑ x : Site d L, (σ x).1) = n →
      0 < (((totalSpinPlus d L twoS ^ n) (vacuumState d L twoS)).ofLp σ).re) := by
  induction n with
  | zero =>
    constructor
    · intro σ
      rw [pow_zero]
      change ((vacuumState d L twoS).ofLp σ).im = 0 ∧ 0 ≤ ((vacuumState d L twoS).ofLp σ).re
      rw [vacuumState_def, configKet_apply]
      split_ifs <;> simp
    · intro σ hσ
      rw [pow_zero]
      change 0 < ((vacuumState d L twoS).ofLp σ).re
      rw [vacuumState_def, configKet_apply]
      have h0 : σ = fun _ ↦ 0 := by
        ext x
        simpa using Finset.sum_eq_zero_iff.mp hσ x (Finset.mem_univ x)
      simp [h0]
  | succ n ih =>
    have hstep : ∀ σ, ((totalSpinPlus d L twoS ^ (n + 1)) (vacuumState d L twoS)).ofLp σ =
        ∑ x : Site d L,
          (spinPlusAt d L twoS x ((totalSpinPlus d L twoS ^ n) (vacuumState d L twoS))).ofLp σ := by
      intro σ
      rw [pow_succ']
      change ((totalSpinPlus d L twoS)
        (((totalSpinPlus d L twoS ^ n) (vacuumState d L twoS)))).ofLp σ = _
      rw [totalSpinPlus_def, sum_apply, WithLp.ofLp_sum]
      simp [Finset.sum_apply]
    constructor
    · intro σ
      rw [hstep σ, Complex.im_sum, Complex.re_sum]
      constructor
      · refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [spinPlusAt_apply_ofLp]
        split_ifs
        · simp [Complex.mul_im, (ih.1 _).1]
        · rfl
      · refine Finset.sum_nonneg fun x _ ↦ ?_
        rw [spinPlusAt_apply_ofLp]
        split_ifs
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (ih.1 _).2
        · simp
    · intro σ hσ
      rw [hstep σ, Complex.re_sum]
      have hex : ∃ x₀ : Site d L, 0 < (σ x₀).1 := by
        by_contra hnone
        push Not at hnone
        have hz : ∑ x : Site d L, (σ x).1 = 0 :=
          Finset.sum_eq_zero fun x _ ↦ Nat.eq_zero_of_le_zero (hnone x)
        omega
      obtain ⟨x₀, hx₀⟩ := hex
      refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
      · rw [spinPlusAt_apply_ofLp]
        split_ifs
        · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg (Real.sqrt_nonneg _) (ih.1 _).2
        · simp
      · rw [spinPlusAt_apply_ofLp]
        simp only [hx₀, ↓reduceDIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        refine mul_pos (Real.sqrt_pos.mpr ?_) (ih.2 _ ?_)
        · have hle : (σ x₀).1 - 1 < twoS := by omega
          have h1 : 0 < ((twoS - ((σ x₀).1 - 1) : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.sub_pos_of_lt hle)
          have h2 : 0 < ((σ x₀).1 : ℝ) := Nat.cast_pos.mpr hx₀
          positivity
        · have hsum_upd :
              (∑ x : Site d L, (Function.update σ x₀ ⟨(σ x₀).1 - 1, by omega⟩ x).1) + 1 =
              ∑ x : Site d L, (σ x).1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
            have hrest :
                ∑ x ∈ Finset.univ.erase x₀,
                  (Function.update σ x₀ ⟨(σ x₀).1 - 1, by omega⟩ x).1 =
                ∑ x ∈ Finset.univ.erase x₀, (σ x).1 :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
            rw [hrest, Function.update_self]
            dsimp
            omega
          omega

/-- The `(2S|Λ| + 1)` ground states `(S^+)^n Ω` (`0 ≤ n ≤ 2S|Λ|`) are all nonzero. -/
theorem pow_totalSpinPlus_vacuum_ne_zero (d L twoS n : ℕ) [NeZero L]
    (hn : n ≤ twoS * Fintype.card (Site d L)) :
    ((totalSpinPlus d L twoS) ^ n) (vacuumState d L twoS) ≠ 0 := by
  have hex : ∀ m ≤ twoS * Fintype.card (Site d L),
      ∃ σ : Site d L → Fin (twoS + 1), (∑ x : Site d L, (σ x).1) = m := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ ↦ 0, by simp⟩
    | succ m ih =>
      obtain ⟨σ, hσ⟩ := ih (Nat.le_of_succ_le hm)
      have hlt : ∃ x₀ : Site d L, (σ x₀).1 < twoS := by
        by_contra hge
        push Not at hge
        have hsum : twoS * Fintype.card (Site d L) ≤ ∑ x : Site d L, (σ x).1 := by
          calc twoS * Fintype.card (Site d L)
            _ = ∑ _x : Site d L, twoS := by simp [mul_comm]
            _ ≤ ∑ x : Site d L, (σ x).1 :=
                Finset.sum_le_sum fun x _ ↦ hge x
        omega
      obtain ⟨x₀, hx₀⟩ := hlt
      refine ⟨Function.update σ x₀ ⟨(σ x₀).1 + 1, by omega⟩, ?_⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
      have hrest : ∑ x ∈ Finset.univ.erase x₀,
          (Function.update σ x₀ ⟨(σ x₀).1 + 1, by omega⟩ x).1 =
          ∑ x ∈ Finset.univ.erase x₀, (σ x).1 :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Function.update_self]
      have hσ' := Finset.add_sum_erase _ (fun x ↦ (σ x).1) (Finset.mem_univ x₀)
      dsimp at *
      omega
  obtain ⟨σ, hσ⟩ := hex n hn
  intro hzero
  have hpos := (pow_totalSpinPlus_vacuum_nonneg_pos d L twoS n).2 σ hσ
  rw [hzero] at hpos
  simp at hpos

end GroundStates

/-! ### 2. Two-Site Spin-Raising Actions and Overlap Identities -/

section TwoSiteVacuum

private lemma fin_one_val_eq {twoS : ℕ} (hS : 1 ≤ twoS) :
    ((1 : Fin (twoS + 1)).1) = 1 := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < twoS + 1)]

/-- Two single-site updates with `a ≠ z` match iff the unordered pairs `{x, y}` and `{u, v}`
coincide. -/
theorem update_pair_eq_iff {α β : Type*} [DecidableEq α] {z a : β} (hza : a ≠ z)
    {x y u v : α} (hxy : x ≠ y) (huv : u ≠ v) :
    Function.update (Function.update (fun _ ↦ z) y a) x a =
      Function.update (Function.update (fun _ ↦ z) v a) u a ↔
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro heq
    have hu := congrFun heq u
    have hv := congrFun heq v
    rw [Function.update_self] at hu
    rw [Function.update_of_ne huv.symm, Function.update_self] at hv
    by_cases hux : u = x
    · left
      refine ⟨hux.symm, ?_⟩
      by_contra hvy
      have hvy' : v ≠ x := by rw [← hux]; exact huv.symm
      rw [Function.update_of_ne hvy', Function.update_of_ne (Ne.symm hvy)] at hv
      exact hza hv.symm
    · have huy : u = y := by
        by_contra huy
        rw [Function.update_of_ne hux, Function.update_of_ne huy] at hu
        exact hza hu.symm
      right
      refine ⟨?_, huy.symm⟩
      by_contra hvx
      have hvx' : v ≠ y := by rw [← huy]; exact huv.symm
      rw [Function.update_of_ne (Ne.symm hvx), Function.update_of_ne hvx'] at hv
      exact hza hv.symm
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext z
      by_cases hzx : z = x
      · subst hzx; simp only [Function.update_of_ne hxy, Function.update_self]
      · by_cases hzy : z = y
        · subst hzy; simp [hzx]
        · simp [hzx, hzy]

/-- Two-site excitation `S^+_u S^+_v Ω` on distinct sites `u ≠ v` (`S ≥ 1/2`). -/
theorem spinPlusAt_spinPlusAt_vacuum_eq {d L twoS : ℕ} [NeZero L]
    (hS : 1 ≤ twoS) {u v : Site d L} (huv : u ≠ v) :
    spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) =
      (twoS : ℂ) • configKet (Function.update (Function.update (fun _ ↦ 0) v 1) u 1) := by
  have h0lt : (0 : Fin (twoS + 1)).1 < twoS := by
    change 0 < twoS; omega
  have h1val : (⟨(0 : Fin (twoS + 1)).1 + 1, by omega⟩ : Fin (twoS + 1)) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < twoS + 1)])
  have hv : spinPlusAt d L twoS v (vacuumState d L twoS) =
      (Real.sqrt (twoS : ℝ) : ℂ) • configKet (Function.update (fun _ ↦ 0) v 1) := by
    rw [vacuumState_def, spinPlusAt_configKet]
    simp only [h0lt, ↓reduceDIte, h1val]
    simp
  have hu_at : (Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) v 1 u).1 = 0 := by
    rw [Function.update_of_ne huv]; rfl
  have h0lt' : 0 < twoS := by omega
  rw [hv, map_smul, spinPlusAt_configKet]
  simp only [hu_at, Nat.sub_zero, zero_add, Nat.cast_one, mul_one, h0lt', ↓reduceDIte, smul_smul]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  congr 3

/-- Same-site double excitation `(S^+_x)^2 Ω` vanishes for `S = 1/2` (`twoS = 1`). -/
theorem spinPlusAt_sq_vacuum_eq {d L twoS : ℕ} [NeZero L]
    (x : Site d L) :
    spinPlusAt d L twoS x (spinPlusAt d L twoS x (vacuumState d L twoS)) =
      if h : 2 ≤ twoS then
        (Real.sqrt ((2 * twoS * (twoS - 1) : ℕ) : ℝ) : ℂ) •
          configKet (Function.update (fun _ ↦ 0) x ⟨2, by omega⟩)
      else 0 := by
  by_cases h0 : twoS = 0
  · subst h0
    have hz : spinPlusAt d L 0 x (vacuumState d L 0) = 0 := by
      rw [vacuumState_def, spinPlusAt_configKet]
      simp
    simp [hz]
  · have hS : 1 ≤ twoS := Nat.one_le_iff_ne_zero.mpr h0
    by_cases h2 : 2 ≤ twoS
    · simp only [h2, ↓reduceDIte]
      have h0lt : (0 : Fin (twoS + 1)).1 < twoS := by
        change 0 < twoS; omega
      have h1val : (⟨(0 : Fin (twoS + 1)).1 + 1, by omega⟩ : Fin (twoS + 1)) = 1 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < twoS + 1)])
      have hv : spinPlusAt d L twoS x (vacuumState d L twoS) =
          (Real.sqrt (twoS : ℝ) : ℂ) • configKet (Function.update (fun _ ↦ 0) x 1) := by
        rw [vacuumState_def, spinPlusAt_configKet]
        simp only [h0lt, ↓reduceDIte, h1val]
        simp
      have hxat :
          (Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) x 1 x).1 = 1 := by
        rw [Function.update_self, fin_one_val_eq hS]
      have hlt2 : 1 < twoS := by omega
      rw [hv, map_smul, spinPlusAt_configKet]
      simp only [hxat, hlt2, ↓reduceDIte, smul_smul]
      have hupd :
          Function.update (Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) x 1) x
            ⟨1 + 1, by omega⟩ =
          Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) x ⟨2, by omega⟩ := by
        rw [Function.update_idem]
      rw [hupd, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2
      simp only [Nat.cast_sub hS, Nat.cast_mul, Nat.cast_ofNat]
      push_cast
      ring_nf
    · have ht1 : twoS = 1 := by omega
      subst ht1
      simp only [Nat.not_ofNat_le_one, ↓reduceDIte]
      change ((spinPlusAt d L 1 x).comp (spinPlusAt d L 1 x)) (vacuumState d L 1) = 0
      rw [spinPlusAt_sq_half_eq_zero, zero_apply]

/-- Inner product `⟪S^+_x S^+_y Ω, S^+_u S^+_v Ω⟫` when `u ≠ v`. -/
theorem inner_spinPlus_pair_vacuum {d L twoS : ℕ} [NeZero L]
    (hS : 1 ≤ twoS) {x y u v : Site d L} (huv : u ≠ v) :
    ⟪spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS)),
        spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS))⟫_ℂ =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then ((twoS : ℝ) ^ 2 : ℂ) else 0 := by
  have h1 : spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)) =
      (twoS : ℂ) • configKet (Function.update (Function.update (fun _ ↦ 0) v 1) u 1) :=
    spinPlusAt_spinPlusAt_vacuum_eq hS huv
  rw [h1, inner_smul_right]
  by_cases hxy : x = y
  · subst hxy
    have hor : ¬ ((x = u ∧ x = v) ∨ (x = v ∧ x = u)) := fun h ↦ by
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact huv (h1'.symm.trans h2')
      · exact huv (h2'.symm.trans h1')
    simp only [hor, ↓reduceIte]
    rw [spinPlusAt_sq_vacuum_eq]
    by_cases h2 : 2 ≤ twoS
    · simp only [h2, ↓reduceDIte, inner_smul_left, inner_configKet_left, configKet_apply]
      have hne : Function.update (Function.update (fun _ : Site d L ↦ (0 : Fin (twoS + 1))) v 1)
          u 1 ≠ Function.update (fun _ ↦ 0) x ⟨2, by omega⟩ := by
        intro heq
        have hx := congrArg (fun f ↦ (f x).1) heq
        rw [Function.update_self] at hx
        dsimp at hx
        by_cases hxu : x = u
        · subst hxu
          rw [Function.update_self, fin_one_val_eq hS] at hx
          omega
        · rw [Function.update_of_ne hxu] at hx
          by_cases hxv : x = v
          · subst hxv
            rw [Function.update_self, fin_one_val_eq hS] at hx
            omega
          · rw [Function.update_of_ne hxv] at hx
            simp at hx
      simp [hne.symm]
    · simp [h2]
  · rw [spinPlusAt_spinPlusAt_vacuum_eq hS hxy, inner_smul_left, inner_configKet_left,
      configKet_apply]
    have h10 : (1 : Fin (twoS + 1)) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h
      rw [fin_one_val_eq hS, Fin.val_zero] at hv; exact Nat.one_ne_zero hv
    simp only [update_pair_eq_iff (α := Site d L) h10 hxy huv]
    split_ifs <;> simp [sq]

/-- Symmetric overlap `⟪S^+_u S^+_v Ω, S^+_x S^+_y Ω⟫` when `u ≠ v`. -/
theorem inner_spinPlus_pair_vacuum_left {d L twoS : ℕ} [NeZero L]
    (hS : 1 ≤ twoS) {u v x y : Site d L} (huv : u ≠ v) :
    ⟪spinPlusAt d L twoS u (spinPlusAt d L twoS v (vacuumState d L twoS)),
        spinPlusAt d L twoS x (spinPlusAt d L twoS y (vacuumState d L twoS))⟫_ℂ =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then ((twoS : ℝ) ^ 2 : ℂ) else 0 := by
  rw [← inner_conj_symm, inner_spinPlus_pair_vacuum hS huv]
  split_ifs <;> simp

end TwoSiteVacuum

end Papers.arxiv_2610_17883
