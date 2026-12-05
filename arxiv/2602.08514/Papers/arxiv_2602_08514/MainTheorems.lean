module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514, https://arxiv.org/abs/2602.08514. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08514.ObstructionsAndCorollaries
import Mathlib.Analysis.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Theorem 1 and Subsection 2.3 Diagonal Normalization for `arXiv:2602.08514`

Formalizes the main theorem (`article.tex` lines 233-237, proof lines 307-390) via the
continued-fraction master conjugation formula, establishes a joint non-vacuity and sharpness
witness at `α = √2` showing `2`-periodic almost reducibility alongside failure of `1`-periodic
almost reducibility, and verifies Subsection 2.3 (`article.tex` lines 484-492).

## Main declarations
- `theorem1_exact_reducible_two_periodic`: exact `C^∞` `2`-periodic reducibility under the
  standing hypotheses of Theorem 1.
- `theorem1_almost_reducible_two_periodic`: `C^∞` `2`-periodic almost reducibility (Theorem 1).
- `theorem1_nonvacuous_witness`: joint satisfiability and sharpness check at `α = √2`.
- `subsec23_deg1_diagonal_normalization`: Subsection 2.3 codimension-lowering diagonal
  normalization for degree-`1` `SU(2)` cocycles.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib
open scoped ContDiff Topology Matrix Matrix.Norms.L2Operator

/-! ### Theorem 1: `2`-Periodic Almost Reducibility (`article.tex:233-237, 307-390`) -/

section TheoremOne

private lemma cocycleIterate_su2Model_toSO3_even (α : ℝ) (k : ℤ) (y : ℝ) :
    Dynamics.cocycleIterate α (TauCeti.SU2.toSO3 ∘ su2Model) (2 * k) y =
      Dynamics.so3RotZ ((k : ℝ) * α) := by
  let M : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := TauCeti.SU2.toSO3 ∘ su2Model
  have htwo (z : ℝ) : Dynamics.cocycleIterate α M 2 z = Dynamics.so3RotZ α := by
    dsimp only [M]
    rw [← Dynamics.cocycleIterate_mul_toSO3]
    simpa only [show su2Model = fun w ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) w from
      funext su2Model_apply] using erratum_cor1_raw_second_iterate_at_zero_toSO3 α z
  have hnat (m : ℕ) (z : ℝ) :
      Dynamics.cocycleIterate α M ((2 * m : ℕ) : ℤ) z = Dynamics.so3RotZ ((m : ℝ) * α) := by
    induction m generalizing z with
    | zero => simp [Dynamics.so3RotZ_zero]
    | succ m ih =>
      rw [show ((2 * (m + 1) : ℕ) : ℤ) = 2 + (2 * m : ℕ) by omega,
        Dynamics.cocycleIterate_add, ih z, htwo, ← Dynamics.so3RotZ_add]
      congr 1; push_cast; ring
  cases k with
  | ofNat m => simpa using hnat m y
  | negSucc m =>
    have hm := Dynamics.cocycleIterate_add α M ((2 * (m + 1) : ℕ) : ℤ) (2 * Int.negSucc m) y
    have hadd : ((2 * (m + 1) : ℕ) : ℤ) + 2 * Int.negSucc m = 0 := by omega
    rw [hadd, Dynamics.cocycleIterate_zero, hnat (m + 1)] at hm
    have hinv := eq_inv_of_mul_eq_one_right hm.symm
    rw [← Dynamics.so3RotZ_neg] at hinv
    rw [hinv, Int.cast_negSucc]
    congr 1; push_cast; ring

private lemma cocycleIterate_su2Model_toSO3_odd (α : ℝ) (k : ℤ) (y : ℝ) :
    Dynamics.cocycleIterate α (TauCeti.SU2.toSO3 ∘ su2Model) (2 * k + 1) y =
      Dynamics.so3AntiDiag * Dynamics.so3RotZ (-y - (k : ℝ) * α) := by
  rw [add_comm (2 * k) 1, Dynamics.cocycleIterate_add, Dynamics.cocycleIterate_one,
    cocycleIterate_su2Model_toSO3_even, Function.comp_apply, toSO3_su2Model, mul_assoc,
    ← Dynamics.so3RotZ_add]
  congr 2; push_cast; ring

private lemma renormalized_master_formula (α : ℝ) (hα_irr : Irrational α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hper : Function.Periodic A 1)
    {n : ℕ} (hn : 1 ≤ n) (B_ren : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hconj : (Dynamics.renormalizedAction (Int.fract α) A n).conjugate B_ren =
      Dynamics.CocycleAction.ofPeriodic (GenContFract.gaussMap^[n] (Int.fract α))
        (TauCeti.SU2.toSO3 ∘ su2Model)) :
    let α₀ := Int.fract α
    let αₙ := GenContFract.gaussMap^[n] α₀
    let Q₀ := Dynamics.cfScaleQ α₀ n
    let Q₁ := Dynamics.cfScaleQ α₀ (n + 1)
    let a := GenContFract.cfDigit α₀
    let q₀ := GenContFract.cfDenSeq a (n - 1)
    let q₁ := GenContFract.cfDenSeq a n
    let m₀ : ℤ := (-1 : ℤ) ^ (n - 1) * (q₀ : ℤ)
    let m₁ : ℤ := (-1 : ℤ) ^ n * (q₁ : ℤ)
    let K : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun x ↦ B_ren (x / Q₀)
    ∀ (r₀ r₁ : ℤ) (x : ℝ),
      K (x + (r₀ : ℝ) * Q₀ + (r₁ : ℝ) * Q₁) *
          Dynamics.cocycleIterate α A (r₀ * m₀ + r₁ * m₁) x * (K x)⁻¹ =
        Dynamics.cocycleIterate αₙ (TauCeti.SU2.toSO3 ∘ su2Model) r₁ (x / Q₀) := by
  intro α₀ αₙ Q₀ Q₁ a q₀ q₁ m₀ m₁ K
  have hα₀_irr : Irrational α₀ := by
    simpa [α₀] using GenContFract.Irrational.iterate_gaussMap_fract hα_irr 0
  have hα₀_pos : 0 < α₀ := lt_of_le_of_ne (Int.fract_nonneg α) hα₀_irr.ne_zero.symm
  have hα₀_lt : α₀ < 1 := Int.fract_lt_one α
  have hQ₀_pos : 0 < Q₀ := Dynamics.cfScaleQ_pos hα₀_irr hα₀_pos hα₀_lt n
  have hQ₁_eq : Q₁ = αₙ * Q₀ := Dynamics.cfScaleQ_succ_eq_gaussMap_mul hα₀_irr hα₀_pos hα₀_lt n
  let p₀ := GenContFract.cfNumSeq a (n - 1)
  let p₁ := GenContFract.cfNumSeq a n
  let k₀ : ℤ := (-1 : ℤ) ^ (n - 1) * (p₀ : ℤ)
  let k₁ : ℤ := (-1 : ℤ) ^ n * (p₁ : ℤ)
  have hfl : α₀ = α - (⌊α⌋ : ℤ) := eq_sub_of_add_eq (Int.fract_add_floor α)
  have hQ₀_signed : (m₀ : ℝ) * α - (k₀ + m₀ * ⌊α⌋ : ℤ) = Q₀ := by
    have hs := Dynamics.cfScaleQ_signed_eq hα₀_irr hα₀_pos hα₀_lt (n - 1)
    rw [Nat.sub_add_cancel hn] at hs
    calc (m₀ : ℝ) * α - ((k₀ + m₀ * ⌊α⌋ : ℤ) : ℝ)
        = (m₀ : ℝ) * α₀ - (k₀ : ℝ) := by rw [hfl]; push_cast; ring
      _ = Q₀ := by simpa [Q₀, m₀, k₀, q₀, p₀, a, α₀] using hs
  have hQ₁_signed : (m₁ : ℝ) * α - (k₁ + m₁ * ⌊α⌋ : ℤ) = Q₁ := by
    have hs := Dynamics.cfScaleQ_signed_eq hα₀_irr hα₀_pos hα₀_lt n
    calc (m₁ : ℝ) * α - ((k₁ + m₁ * ⌊α⌋ : ℤ) : ℝ)
        = (m₁ : ℝ) * α₀ - (k₁ : ℝ) := by rw [hfl]; push_cast; ring
      _ = Q₁ := by simpa [Q₁, m₁, k₁, q₁, p₁, a, α₀] using hs
  let T (r₀ r₁ : ℤ) (x : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    K (x + (r₀ : ℝ) * Q₀ + (r₁ : ℝ) * Q₁) *
      Dynamics.cocycleIterate α A (r₀ * m₀ + r₁ * m₁) x * (K x)⁻¹
  have hT_add (r₀ r₁ s₀ s₁ : ℤ) (x : ℝ) :
      T (r₀ + s₀) (r₁ + s₁) x =
        T s₀ s₁ (x + (r₀ : ℝ) * Q₀ + (r₁ : ℝ) * Q₁) * T r₀ r₁ x := by
    let R : ℤ := r₀ * (k₀ + m₀ * ⌊α⌋) + r₁ * (k₁ + m₁ * ⌊α⌋)
    have hshift_x : x + (r₀ : ℝ) * Q₀ + (r₁ : ℝ) * Q₁ =
        (x + ((r₀ * m₀ + r₁ * m₁ : ℤ) : ℝ) * α) + (-R : ℤ) • (1 : ℝ) := by
      have h0 : Q₀ = (m₀ : ℝ) * α - ((k₀ : ℝ) + (m₀ : ℝ) * (⌊α⌋ : ℝ)) := by
        push_cast at hQ₀_signed; exact hQ₀_signed.symm
      have h1 : Q₁ = (m₁ : ℝ) * α - ((k₁ : ℝ) + (m₁ : ℝ) * (⌊α⌋ : ℝ)) := by
        push_cast at hQ₁_signed; exact hQ₁_signed.symm
      simp only [zsmul_eq_mul, mul_one, R]; rw [h0, h1]; push_cast; ring
    have hper_s := (Dynamics.cocycleIterate_periodic α hper (s₀ * m₀ + s₁ * m₁)).zsmul (-R)
      (x + ((r₀ * m₀ + r₁ * m₁ : ℤ) : ℝ) * α)
    rw [← hshift_x] at hper_s
    have hcomb : (r₀ + s₀) * m₀ + (r₁ + s₁) * m₁ = (s₀ * m₀ + s₁ * m₁) + (r₀ * m₀ + r₁ * m₁) := by
      ring
    simp only [T]
    rw [hcomb, Dynamics.cocycleIterate_add, ← hper_s]
    have hx : x + ((r₀ + s₀ : ℤ) : ℝ) * Q₀ + ((r₁ + s₁ : ℤ) : ℝ) * Q₁ =
        (x + (r₀ : ℝ) * Q₀ + (r₁ : ℝ) * Q₁) + (s₀ : ℝ) * Q₀ + (s₁ : ℝ) * Q₁ := by
      push_cast; ring
    rw [hx]
    group
  have hT10 (x : ℝ) : T 1 0 x = 1 := by
    have hm0 := congrFun (congrArg Dynamics.CocycleAction.map₀ hconj) (x / Q₀)
    simp only [Dynamics.CocycleAction.conjugate_map₀_apply,
      Dynamics.renormalizedAction_step₀, Dynamics.renormalizedAction_map₀_apply,
      Dynamics.CocycleAction.ofPeriodic_map₀_apply, show n ≠ 0 by omega, ↓reduceIte,
      Dynamics.conjugateCocycle_apply, cocycleIterate_fract_eq α hper] at hm0
    dsimp only [α₀, Q₀] at hQ₀_pos hm0
    rw [mul_div_cancel₀ _ hQ₀_pos.ne'] at hm0
    dsimp only [T, K, m₀, q₀, a, α₀, Q₀]
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero]
    rwa [add_div, div_self hQ₀_pos.ne']
  have hT01 (x : ℝ) : T 0 1 x = TauCeti.SU2.toSO3 (su2Model (x / Q₀)) := by
    have hm1 := congrFun (congrArg Dynamics.CocycleAction.map₁ hconj) (x / Q₀)
    simp only [Dynamics.CocycleAction.conjugate_map₁_apply,
      Dynamics.renormalizedAction_step₁, Dynamics.renormalizedAction_map₁_apply,
      Dynamics.CocycleAction.ofPeriodic_map₁_apply, Dynamics.conjugateCocycle_apply,
      cocycleIterate_fract_eq α hper] at hm1
    dsimp only [α₀, αₙ, Q₀, Q₁] at hQ₀_pos hQ₁_eq hm1
    rw [mul_div_cancel₀ _ hQ₀_pos.ne'] at hm1
    dsimp only [T, K, m₁, q₁, a, α₀, αₙ, Q₀, Q₁]
    simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add, add_zero]
    rwa [hQ₁_eq, add_div, mul_div_cancel_right₀ _ hQ₀_pos.ne']
  have hTr0 (r₀ : ℤ) (x : ℝ) : T r₀ 0 x = 1 := by
    revert x
    induction r₀ using Int.induction_on with
    | zero =>
      intro x; dsimp only [T]
      simp only [Int.cast_zero, zero_mul, add_zero, Dynamics.cocycleIterate_zero, mul_one,
        mul_inv_cancel]
    | succ r₀ ih =>
      intro x
      have h := hT_add (r₀ : ℤ) 0 1 0 x
      simp only [add_zero, Int.cast_zero, zero_mul] at h
      rw [h, ih x, hT10, mul_one]
    | pred r₀ ih =>
      intro x
      set j : ℤ := -(r₀ : ℤ)
      have h := hT_add (j - 1) 0 1 0 x
      simp only [sub_add_cancel, add_zero, Int.cast_zero, zero_mul] at h
      rw [hT10, one_mul] at h
      exact h.symm.trans (ih x)
  have hT0r (r₁ : ℤ) (x : ℝ) :
      T 0 r₁ x = Dynamics.cocycleIterate αₙ (TauCeti.SU2.toSO3 ∘ su2Model) r₁ (x / Q₀) := by
    revert x
    induction r₁ using Int.induction_on with
    | zero =>
      intro x; dsimp only [T]
      simp only [Int.cast_zero, zero_mul, add_zero, Dynamics.cocycleIterate_zero, mul_one,
        mul_inv_cancel]
    | succ r₁ ih =>
      intro x
      have h := hT_add 0 (r₁ : ℤ) 0 1 x
      simp only [Int.cast_zero, zero_mul, add_zero] at h
      rw [h, ih x, hT01, Dynamics.cocycleIterate_add_one]
      congr 2; rw [hQ₁_eq]; field_simp [hQ₀_pos.ne']
    | pred r₁ ih =>
      intro x
      set j : ℤ := -(r₁ : ℤ)
      have h := hT_add 0 (j - 1) 0 1 x
      simp only [sub_add_cancel, Int.cast_zero, zero_mul, add_zero] at h
      rw [hT01, ih x, show (x + ((j - 1 : ℤ) : ℝ) * Q₁) / Q₀ =
          x / Q₀ + ((j - 1 : ℤ) : ℝ) * αₙ by
        rw [hQ₁_eq]; field_simp [hQ₀_pos.ne']] at h
      have hi := Dynamics.cocycleIterate_add_one αₙ (TauCeti.SU2.toSO3 ∘ su2Model) (j - 1)
        (x / Q₀)
      rw [sub_add_cancel] at hi
      exact mul_left_cancel (h.symm.trans hi)
  intro r₀ r₁ x
  change T r₀ r₁ x = _
  have hsplit := hT_add r₀ 0 0 r₁ x
  simp only [add_zero, zero_add, Int.cast_zero, zero_mul] at hsplit
  rw [hsplit, hTr0 r₀ x, mul_one, hT0r r₁,
    show (x + (r₀ : ℝ) * Q₀) / Q₀ = x / Q₀ + (r₀ : ℤ) • (1 : ℝ) by
      simp only [zsmul_eq_mul, mul_one]; field_simp [hQ₀_pos.ne'],
    (Dynamics.cocycleIterate_periodic αₙ isSmoothPeriodicSO3_toSO3_su2Model.periodic r₁).zsmul]

/-- **Exact `2`-periodic reducibility (refined Theorem 1)**: every cocycle satisfying Theorem 1
admits a `C^∞` `2`-periodic conjugation `B` reducing `(α, A)` to a constant `C : SO(3)`. -/
theorem theorem1_exact_reducible_two_periodic (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c)) :
    ∃ (B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (C : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      Dynamics.IsSmoothPeriodicSO3 2 B ∧
      ∀ x : ℝ, Dynamics.conjugateCocycle α B A x = C := by
  obtain ⟨n, hn1, _, B_ren, hB_cd, hconj⟩ := Filter.frequently_atTop.mp
    (prop1_renormalization_exact_model γ τ α hdual hA hdeg hnon) 1
  have hα_irr : Irrational α := (Dynamics.isDualRDC_iff.mp hdual).1
  let α₀ := Int.fract α
  have hα₀_irr : Irrational α₀ := by
    simpa [α₀] using GenContFract.Irrational.iterate_gaussMap_fract hα_irr 0
  have hα₀_pos : 0 < α₀ := lt_of_le_of_ne (Int.fract_nonneg α) hα₀_irr.ne_zero.symm
  have hα₀_lt : α₀ < 1 := Int.fract_lt_one α
  let αₙ := GenContFract.gaussMap^[n] α₀
  let Q₀ := Dynamics.cfScaleQ α₀ n
  let Q₁ := Dynamics.cfScaleQ α₀ (n + 1)
  have hQ₀_pos : 0 < Q₀ := Dynamics.cfScaleQ_pos hα₀_irr hα₀_pos hα₀_lt n
  have hQ₁_eq : Q₁ = αₙ * Q₀ := Dynamics.cfScaleQ_succ_eq_gaussMap_mul hα₀_irr hα₀_pos hα₀_lt n
  let a := GenContFract.cfDigit α₀
  let q₀ := GenContFract.cfDenSeq a (n - 1); let q₁ := GenContFract.cfDenSeq a n
  let p₀ := GenContFract.cfNumSeq a (n - 1); let p₁ := GenContFract.cfNumSeq a n
  let m₀ : ℤ := (-1 : ℤ) ^ (n - 1) * (q₀ : ℤ); let m₁ : ℤ := (-1 : ℤ) ^ n * (q₁ : ℤ)
  let k₀ : ℤ := (-1 : ℤ) ^ (n - 1) * (p₀ : ℤ); let k₁ : ℤ := (-1 : ℤ) ^ n * (p₁ : ℤ)
  have ha0 : a 0 = 0 := GenContFract.cfDigit_zero α₀
  let s : ℤ := (-1 : ℤ) ^ (n - 1)
  have hss : s * s = 1 := by dsimp only [s]; rw [← mul_pow]; norm_num
  have hpow_n : (-1 : ℤ) ^ n = -s := by
    rw [show n = (n - 1) + 1 by omega, pow_succ]; dsimp only [s]; ring
  have hpq_det : (p₀ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₀ : ℤ) = -s := by
    have hcas := GenContFract.cfNumSeqInt_mul_cfDenSeq_sub 0 a (n - 1)
    rw [show n - 1 + 1 = n by omega, show (0 : ℤ) = (a 0 : ℤ) by simp [ha0],
      GenContFract.cfNumSeqInt_natCast, GenContFract.cfNumSeqInt_natCast] at hcas
    exact hcas.trans hpow_n
  have hm₀_eq : m₀ = s * (q₀ : ℤ) := rfl
  have hm₁_eq : m₁ = -s * (q₁ : ℤ) := by dsimp only [m₁]; rw [hpow_n]
  have hk₀_eq : k₀ = s * (p₀ : ℤ) := rfl
  have hk₁_eq : k₁ = -s * (p₁ : ℤ) := by dsimp only [k₁]; rw [hpow_n]
  have hqm : (q₁ : ℤ) * m₀ + (q₀ : ℤ) * m₁ = 0 := by rw [hm₀_eq, hm₁_eq]; ring
  have hpm : (p₁ : ℤ) * m₀ + (p₀ : ℤ) * m₁ = 1 := by
    calc (p₁ : ℤ) * m₀ + (p₀ : ℤ) * m₁
        = -s * ((p₀ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₀ : ℤ)) := by
            rw [hm₀_eq, hm₁_eq]; ring
      _ = -s * (-s) := by rw [hpq_det]
      _ = s * s := by ring
      _ = 1 := hss
  have hqk : (q₁ : ℤ) * k₀ + (q₀ : ℤ) * k₁ = -1 := by
    calc (q₁ : ℤ) * k₀ + (q₀ : ℤ) * k₁
        = s * ((p₀ : ℤ) * (q₁ : ℤ) - (p₁ : ℤ) * (q₀ : ℤ)) := by
            rw [hk₀_eq, hk₁_eq]; ring
      _ = s * (-s) := by rw [hpq_det]
      _ = -(s * s) := by ring
      _ = -1 := by rw [hss]
  have hpk : (p₁ : ℤ) * k₀ + (p₀ : ℤ) * k₁ = 0 := by rw [hk₀_eq, hk₁_eq]; ring
  have hQ₀_signed : (m₀ : ℝ) * α₀ - (k₀ : ℝ) = Q₀ := by
    have hs := Dynamics.cfScaleQ_signed_eq hα₀_irr hα₀_pos hα₀_lt (n - 1)
    rw [Nat.sub_add_cancel hn1] at hs; simpa [Q₀, m₀, k₀, q₀, p₀, a] using hs
  have hQ₁_signed : (m₁ : ℝ) * α₀ - (k₁ : ℝ) = Q₁ := by
    have hs := Dynamics.cfScaleQ_signed_eq hα₀_irr hα₀_pos hα₀_lt n
    simpa [Q₁, m₁, k₁, q₁, p₁, a] using hs
  have hqQ : (q₁ : ℝ) * Q₀ + (q₀ : ℝ) * Q₁ = 1 := by
    have h1 : (q₁ : ℝ) * ((m₀ : ℝ) * α₀ - (k₀ : ℝ)) +
        (q₀ : ℝ) * ((m₁ : ℝ) * α₀ - (k₁ : ℝ)) =
        (((q₁ : ℤ) * m₀ + (q₀ : ℤ) * m₁ : ℤ) : ℝ) * α₀ -
          (((q₁ : ℤ) * k₀ + (q₀ : ℤ) * k₁ : ℤ) : ℝ) := by
      push_cast; ring
    rw [hQ₀_signed, hQ₁_signed, hqm, hqk] at h1
    simpa using h1
  let d₀ : ℤ := (p₁ : ℤ) + ⌊α⌋ * (q₁ : ℤ)
  let d₁ : ℤ := (p₀ : ℤ) + ⌊α⌋ * (q₀ : ℤ)
  have hdm : d₀ * m₀ + d₁ * m₁ = 1 := by
    dsimp only [d₀, d₁]; linear_combination hpm + ⌊α⌋ * hqm
  have hdQ : (d₀ : ℝ) * Q₀ + (d₁ : ℝ) * Q₁ = α := by
    have hpQ : (p₁ : ℝ) * Q₀ + (p₀ : ℝ) * Q₁ = α₀ := by
      have h1 : (p₁ : ℝ) * ((m₀ : ℝ) * α₀ - (k₀ : ℝ)) +
          (p₀ : ℝ) * ((m₁ : ℝ) * α₀ - (k₁ : ℝ)) =
          (((p₁ : ℤ) * m₀ + (p₀ : ℤ) * m₁ : ℤ) : ℝ) * α₀ -
            (((p₁ : ℤ) * k₀ + (p₀ : ℤ) * k₁ : ℤ) : ℝ) := by
        push_cast; ring
      rw [hQ₀_signed, hQ₁_signed, hpm, hpk] at h1
      simpa using h1
    have hfl : α₀ + (⌊α⌋ : ℝ) = α := Int.fract_add_floor α
    dsimp only [d₀, d₁]; push_cast
    linear_combination hpQ + (⌊α⌋ : ℝ) * hqQ + hfl
  have hinvQ₀ : 1 / Q₀ = (q₁ : ℝ) + (q₀ : ℝ) * αₙ := by
    rw [div_eq_iff hQ₀_pos.ne']
    rw [add_mul, mul_assoc, ← hQ₁_eq, hqQ]
  let K : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun x ↦ B_ren (x / Q₀)
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (K x : Matrix (Fin 3) (Fin 3) ℝ)) :=
    hB_cd.comp (contDiff_id.div_const Q₀)
  have hmaster := renormalized_master_formula α hα_irr hA.periodic hn1 B_ren hconj
  have hK_per2 (x : ℝ) : K (x + 2) = Dynamics.so3RotZ ((q₀ : ℝ) * αₙ) * K x := by
    have hm := hmaster (2 * (q₁ : ℤ)) (2 * (q₀ : ℤ)) x
    have h2Q : x + ((2 * (q₁ : ℤ) : ℤ) : ℝ) * Q₀ + ((2 * (q₀ : ℤ) : ℤ) : ℝ) * Q₁ = x + 2 := by
      push_cast; linear_combination 2 * hqQ
    have h2m : 2 * (q₁ : ℤ) * m₀ + 2 * (q₀ : ℤ) * m₁ = 0 := by linear_combination 2 * hqm
    rw [h2Q, h2m, Dynamics.cocycleIterate_zero, mul_one,
      cocycleIterate_su2Model_toSO3_even αₙ (q₀ : ℤ) (x / Q₀), Int.cast_natCast] at hm
    dsimp only [K, α₀, αₙ, Q₀, q₀, a] at hm ⊢
    rw [← hm, mul_assoc, inv_mul_cancel, mul_one]
  have hK_alpha (x : ℝ) :
      K (x + α) * A x * (K x)⁻¹ =
        Dynamics.cocycleIterate αₙ (TauCeti.SU2.toSO3 ∘ su2Model) d₁ (x / Q₀) := by
    have hm := hmaster d₀ d₁ x
    rwa [show x + (d₀ : ℝ) * Q₀ + (d₁ : ℝ) * Q₁ = x + α by linear_combination hdQ,
      hdm, Dynamics.cocycleIterate_one] at hm
  rcases Int.even_or_odd d₁ with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [← two_mul] at hk
    let β : ℝ := (q₀ : ℝ) * αₙ / 2
    let B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun x ↦ Dynamics.so3RotZ (-β * x) * K x
    refine ⟨B, Dynamics.so3RotZ ((k : ℝ) * αₙ - β * α),
      (Dynamics.isSmoothPeriodicSO3_def 2 B).mpr ⟨?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (Dynamics.contDiff_coe_so3RotZ.comp (contDiff_const.mul contDiff_id)).mul hK_cd
    · dsimp only [B]
      rw [hK_per2 x, ← mul_assoc, ← Dynamics.so3RotZ_add]
      congr 2; dsimp only [β]; ring
    · rw [Dynamics.conjugateCocycle_apply]
      dsimp only [B]
      rw [mul_inv_rev, ← Dynamics.so3RotZ_neg,
        show Dynamics.so3RotZ (-(-β * x)) = Dynamics.so3RotZ (β * x) by congr 1; ring,
        show Dynamics.so3RotZ (-β * (x + α)) * K (x + α) * A x *
            ((K x)⁻¹ * Dynamics.so3RotZ (β * x)) =
          Dynamics.so3RotZ (-β * (x + α)) * (K (x + α) * A x * (K x)⁻¹) *
            Dynamics.so3RotZ (β * x) by simp only [mul_assoc],
        hK_alpha x, hk, cocycleIterate_su2Model_toSO3_even, ← Dynamics.so3RotZ_add,
        ← Dynamics.so3RotZ_add]
      congr 1; ring
  · let B : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun x ↦ Dynamics.so3RotZ (-x / (2 * Q₀)) * K x
    refine ⟨B, Dynamics.so3AntiDiag * Dynamics.so3RotZ (α / (2 * Q₀) - (k : ℝ) * αₙ),
      (Dynamics.isSmoothPeriodicSO3_def 2 B).mpr ⟨?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · exact (Dynamics.contDiff_coe_so3RotZ.comp
        (contDiff_id.neg.div_const (2 * Q₀))).mul hK_cd
    · dsimp only [B]
      have hrot : Dynamics.so3RotZ (-1 / Q₀) * Dynamics.so3RotZ ((q₀ : ℝ) * αₙ) = 1 := by
        rw [← Dynamics.so3RotZ_add]
        have hsum : -1 / Q₀ + (q₀ : ℝ) * αₙ = 0 + (-(q₁ : ℤ) : ℤ) • (1 : ℝ) := by
          simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_natCast]
          rw [show -1 / Q₀ = -(1 / Q₀) by ring, hinvQ₀]; ring
        rw [hsum, Dynamics.periodic_so3RotZ.zsmul, Dynamics.so3RotZ_zero]
      rw [hK_per2 x, show -(x + 2) / (2 * Q₀) = -x / (2 * Q₀) + (-1 / Q₀) by
          field_simp [hQ₀_pos.ne']; ring,
        Dynamics.so3RotZ_add, mul_assoc (Dynamics.so3RotZ (-x / (2 * Q₀))),
        ← mul_assoc (Dynamics.so3RotZ (-1 / Q₀)), hrot, one_mul]
    · have hswap (u : ℝ) : Dynamics.so3RotZ u * Dynamics.so3AntiDiag =
          Dynamics.so3AntiDiag * Dynamics.so3RotZ (-u) := by
        have h := congrArg (· * Dynamics.so3AntiDiag)
          (Dynamics.so3AntiDiag_conj_so3RotZ (-u))
        rw [mul_assoc, inv_mul_cancel, mul_one, neg_neg] at h
        exact h.symm
      rw [Dynamics.conjugateCocycle_apply]
      dsimp only [B]
      rw [mul_inv_rev, ← Dynamics.so3RotZ_neg,
        show Dynamics.so3RotZ (-(-x / (2 * Q₀))) = Dynamics.so3RotZ (x / (2 * Q₀)) by
          congr 1; ring,
        show Dynamics.so3RotZ (-(x + α) / (2 * Q₀)) * K (x + α) * A x *
            ((K x)⁻¹ * Dynamics.so3RotZ (x / (2 * Q₀))) =
          Dynamics.so3RotZ (-(x + α) / (2 * Q₀)) * (K (x + α) * A x * (K x)⁻¹) *
            Dynamics.so3RotZ (x / (2 * Q₀)) by simp only [mul_assoc],
        hK_alpha x, hk, cocycleIterate_su2Model_toSO3_odd,
        ← mul_assoc (Dynamics.so3RotZ (-(x + α) / (2 * Q₀))), hswap, mul_assoc, mul_assoc,
        ← Dynamics.so3RotZ_add, ← Dynamics.so3RotZ_add]
      congr 2; field_simp [hQ₀_pos.ne']; ring

/-- **Theorem 1 (`article.tex` lines 233-237)**: if `(α, A)` is `C^∞` `1`-periodic in `SO(3)`,
has zero degree, is not homotopic to any constant loop, and `α ∈ IsDualRDC γ τ`, then `(α, A)` is
`C^∞` almost reducible by `2`-periodic conjugations. -/
theorem theorem1_almost_reducible_two_periodic (γ τ α : ℝ)
    (hdual : Dynamics.IsDualRDC γ τ α)
    {A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hA : Dynamics.IsSmoothPeriodicSO3 1 A) (hdeg : Dynamics.HasZeroDegreeSO3 α A)
    (hnon : ¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ContinuousMap.Homotopic (Dynamics.toAddCircleMap A hA.periodic hA.continuous)
        (ContinuousMap.const UnitAddCircle c)) :
    Dynamics.IsSmoothAlmostReduciblePer 2 α A := by
  obtain ⟨B, C, hB, hconj⟩ := theorem1_exact_reducible_two_periodic γ τ α hdual hA hdeg hnon
  have hA_eq : A = Dynamics.conjugateCocycle α (fun x ↦ (B x)⁻¹) (fun _ ↦ C) := by
    have hfun : Dynamics.conjugateCocycle α B A = fun _ ↦ C := funext hconj
    rw [← hfun, Dynamics.conjugateCocycle_inv_self]
  rw [hA_eq]
  exact (Dynamics.isSmoothAlmostReduciblePer_const (by norm_num) α C).mono_conjugate α hB.inv

/-- **Joint non-vacuity and sharpness witness for Theorem 1**: `(√2, x ↦ so3AntiDiag * so3RotZ x)`
simultaneously satisfies every hypothesis of Theorem 1 (`IsDualRDC 16 1`, `C^∞` `1`-periodic, zero
degree, non-null-homotopic), is `2`-periodic `C^∞` almost reducible, and is not `1`-periodic `C^∞`
almost reducible. -/
theorem theorem1_nonvacuous_witness :
    let A : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      fun x ↦ Dynamics.so3AntiDiag * Dynamics.so3RotZ x
    Dynamics.IsDualRDC 16 1 (Real.sqrt 2) ∧
      Dynamics.IsSmoothPeriodicSO3 1 A ∧
      Dynamics.HasZeroDegreeSO3 (Real.sqrt 2) A ∧
      (¬ ∃ c : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ContinuousMap.Homotopic
          (Dynamics.toAddCircleMap A (Function.Periodic.mul (fun _ ↦ rfl) Dynamics.periodic_so3RotZ)
            (continuous_const.mul Dynamics.isSmoothPeriodicSO3_so3RotZ.continuous))
          (ContinuousMap.const UnitAddCircle c)) ∧
      Dynamics.IsSmoothAlmostReduciblePer 2 (Real.sqrt 2) A ∧
      ¬ Dynamics.IsSmoothAlmostReducible (Real.sqrt 2) A := by
  intro A
  obtain ⟨hsm, hdeg, _, hnon⟩ :=
    anticommuting_so3RotZ_example (Real.sqrt 2) Dynamics.so3AntiDiag
      Dynamics.so3AntiDiag_conj_so3RotZ
  refine ⟨Dynamics.isDualRDC_sqrt_two, hsm, hdeg, hnon, ?_, ?_⟩
  · exact theorem1_almost_reducible_two_periodic 16 1 (Real.sqrt 2)
      Dynamics.isDualRDC_sqrt_two hsm hdeg hnon
  · exact not_isSmoothAlmostReducible_of_nonhomotopic (Real.sqrt 2) hsm hnon

end TheoremOne

/-! ### Subsection 2.3: Degree-`1` Diagonal Normalization (`article.tex:484-492`) -/

section SubsecTwoThree

/-- **Subsection 2.3 (`article.tex` lines 484-492)**: conjugating the degree-`1` normal form
obstruction `su2Geodesic 1 x * su2Exp 0 (z₀ + z₁ e^{2π i x})` by the constant diagonal matrix
`D = su2Geodesic (1 / 2) (-arg z₀ / (2π))` normalizes `z₀` to `‖z₀‖ ∈ ℝ≥0`, lowering the real
obstruction dimension from `finrank ℝ (ℂ × ℂ) = 4` to `finrank ℝ (ℝ × ℂ) = 3`. -/
theorem subsec23_deg1_diagonal_normalization (z₀ z₁ : ℂ) :
    let θ : ℝ := Complex.arg z₀ / (2 * Real.pi)
    let D : TauCeti.SU2 := Dynamics.su2Geodesic (1 / 2) (-θ)
    let z₁' : ℂ := Complex.exp (-2 * Real.pi * (θ : ℂ) * Complex.I) * z₁
    Module.finrank ℝ (ℂ × ℂ) = 4 ∧
      Module.finrank ℝ (ℝ × ℂ) = 3 ∧
      ∀ x : ℝ,
        D * (Dynamics.su2Geodesic 1 x *
            Dynamics.su2Exp 0 (z₀ + z₁ * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I))) *
            D⁻¹ =
          Dynamics.su2Geodesic 1 x *
            Dynamics.su2Exp 0
              ((‖z₀‖ : ℂ) + z₁' * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)) := by
  intro θ D z₁'
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · rw [Module.finrank_prod, Complex.finrank_real_complex]
  · rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  · have hcomm : D * Dynamics.su2Geodesic 1 x = Dynamics.su2Geodesic 1 x * D := by
      dsimp only [D]
      apply Subtype.ext; simp only [Submonoid.coe_mul, Dynamics.coe_su2Geodesic]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    have hconj := Dynamics.su2Geodesic_conj_su2Exp (1 / 2) (-θ) 0
      (z₀ + z₁ * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I))
    have hexp_eq : 4 * Real.pi * ((1 / 2 : ℝ) : ℂ) * ((-θ : ℝ) : ℂ) * Complex.I =
        -2 * Real.pi * (θ : ℂ) * Complex.I := by
      push_cast; ring
    have hz₀ : Complex.exp (-2 * Real.pi * (θ : ℂ) * Complex.I) * z₀ = (‖z₀‖ : ℂ) := by
      have harg : -2 * Real.pi * (θ : ℂ) * Complex.I = -(Complex.arg z₀ * Complex.I) := by
        dsimp only [θ]; push_cast
        rw [div_eq_mul_inv]
        have hp : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        calc -2 * (Real.pi : ℂ) * ((Complex.arg z₀ : ℂ) * (2 * (Real.pi : ℂ))⁻¹) * Complex.I
            = -((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) * (Complex.arg z₀ : ℂ) *
                Complex.I := by ring
          _ = -(Complex.arg z₀ * Complex.I) := by rw [mul_inv_cancel₀ hp]; ring
      rw [harg]
      conv_lhs => rhs; rw [← Complex.norm_mul_exp_arg_mul_I z₀]
      calc Complex.exp (-(Complex.arg z₀ * Complex.I)) *
            (↑‖z₀‖ * Complex.exp (Complex.arg z₀ * Complex.I))
          = ↑‖z₀‖ * (Complex.exp (-(Complex.arg z₀ * Complex.I)) *
              Complex.exp (Complex.arg z₀ * Complex.I)) := by ring
        _ = ↑‖z₀‖ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    calc D * (Dynamics.su2Geodesic 1 x *
            Dynamics.su2Exp 0 (z₀ + z₁ * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I))) *
            D⁻¹
        = Dynamics.su2Geodesic 1 x * (D *
            Dynamics.su2Exp 0 (z₀ + z₁ * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)) *
            D⁻¹) := by
          rw [← mul_assoc D (Dynamics.su2Geodesic 1 x), hcomm, mul_assoc, mul_assoc, ← mul_assoc D]
      _ = Dynamics.su2Geodesic 1 x *
            Dynamics.su2Exp 0
              ((‖z₀‖ : ℂ) + z₁' * Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I)) := by
          dsimp only [D]
          rw [hconj, hexp_eq, mul_add, hz₀, ← mul_assoc]

end SubsecTwoThree

end Papers.arxiv_2602_08514
