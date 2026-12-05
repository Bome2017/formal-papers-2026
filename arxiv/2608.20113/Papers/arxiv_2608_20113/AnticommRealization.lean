module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jędrzej Stempin, Santiago Llorens, Felix
   Huber, "Counterexamples to the fractional coloring conjecture for triply efficient shadow
   tomography", arXiv:2608.20113, https://arxiv.org/abs/2608.20113. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_20113.PauliStrings

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anticommutation Realizations, Compactness Attainment, and Symplectic Algebra

This module defines finite-dimensional Hermitian-involution anticommutation realizations of a
simple graph `G`, defines `betaOfRealization` and `betaNumber` (Eq. (12) / `eq:beta-number` and
Eq. (29) / `eq:beta-def2` of `arXiv:2608.20113`), proves compactness attainment of the supremum
over density matrices, and develops the alternating `𝔽₂`-bilinear form `graphForm`, its Darboux
spanning basis, and the universal ordered-product algebra `hermWord` used to establish realization
independence in `Papers.arxiv_2608_20113.RealizationIndependence`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_20113

open Matrix Finset SimpleGraph Cslib.BitString Cslib.Quantum
open scoped ComplexOrder MatrixOrder

/-! ### 1. Anticommutation Realizations, `β`-Number, and Compactness Attainment -/

section Realizations

/-- A finite-dimensional **anticommutation realization** of a simple graph `G` on `V`: Hermitian
involutions `A v` on `ℂ^κ` where adjacent vertices anticommute and non-adjacent vertices commute.
This subsumes both unsigned and `±`-signed Pauli string realizations (`main.tex:328`). -/
structure IsAnticommRealization {V κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph V) (A : V → Matrix κ κ ℂ) : Prop where
  /-- Every observable is Hermitian. -/
  isHermitian : ∀ v : V, (A v).IsHermitian
  /-- Every observable squares to the identity. -/
  mul_self : ∀ v : V, A v * A v = 1
  /-- Adjacent observables anticommute. -/
  anticomm_of_adj : ∀ {u v : V}, G.Adj u v → A u * A v = -(A v * A u)
  /-- Non-adjacent observables commute. -/
  comm_of_not_adj : ∀ {u v : V}, ¬ G.Adj u v → A u * A v = A v * A u

/-- Every unsigned Pauli realization `f : G ↪g pauliAnticommGraph n` is an
`IsAnticommRealization`. -/
theorem isAnticommRealization_pauliRealization {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : G ↪g pauliAnticommGraph n) :
    IsAnticommRealization G (fun v ↦ pauliMatrix (f v)) where
  isHermitian v := pauliMatrix_isHermitian (f v)
  mul_self v := pauliMatrix_mul_self (f v)
  anticomm_of_adj {u v} h := (pauliAnticommGraph_adj_iff_anticommute).mp (f.map_rel_iff.mpr h)
  comm_of_not_adj {u v} h := by
    have hnot : ¬ (pauliAnticommGraph n).Adj (f u) (f v) := fun hadj ↦ h (f.map_rel_iff.mp hadj)
    rw [pauliAnticommGraph_adj_iff_anticommute, pauliMatrix_anticommute_iff] at hnot
    have hfalse : (f u).symp (f v) = false := Bool.eq_false_iff.mpr hnot
    exact (pauliMatrix_commute_iff (f u) (f v)).mpr hfalse

/-- Every `±`-signed Pauli realization is an `IsAnticommRealization`. -/
theorem isAnticommRealization_signedPauli {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : G ↪g pauliAnticommGraph n) (s : V → Bool) :
    IsAnticommRealization G (fun v ↦ (signVal (s v) : ℂ) • pauliMatrix (f v)) where
  isHermitian v := by
    rw [IsHermitian, conjTranspose_smul, (pauliMatrix_isHermitian (f v)).eq]
    simp
  mul_self v := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliMatrix_mul_self]
    have h1 : (signVal (s v) : ℂ) * (signVal (s v) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (s v)
    rw [h1, one_smul]
  anticomm_of_adj {u v} h := by
    have hbase := (isAnticommRealization_pauliRealization f).anticomm_of_adj h
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hbase, smul_neg, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm (signVal (s u) : ℂ)]
  comm_of_not_adj {u v} h := by
    have hbase := (isAnticommRealization_pauliRealization f).comm_of_not_adj h
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hbase, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (signVal (s u) : ℂ)]

/-- The `β`-value `sup_ρ ∑ v, tr(ρ A_v)^2` of a realization `A` (Eq. (12) / `eq:beta-number`). -/
noncomputable def betaOfRealization {V κ : Type*} [Fintype V] [Fintype κ]
    (A : V → Matrix κ κ ℂ) : ℝ :=
  sSup {t : ℝ | ∃ ρ : Matrix κ κ ℂ, IsDensityMatrix ρ ∧
    ∑ v : V, ((ρ * A v).trace).re ^ 2 = t}

/-- The **`β`-number** (commutativity index) of a finite simple graph `G`
(Eq. (12) / `eq:beta-number` and Eq. (29) / `eq:beta-def2`), defined via its canonical Pauli
realization and shown in `RealizationIndependence` to be independent of the realization. -/
noncomputable def betaNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  betaOfRealization (fun v ↦ pauliMatrix (canonicalPauliRealization G v))

/-- Unfolding `betaNumber G` as the `β`-value of its canonical Pauli realization. -/
theorem betaNumber_eq_betaOfRealization {V : Type*} [Fintype V] (G : SimpleGraph V) :
    betaNumber G = betaOfRealization (fun v ↦ pauliMatrix (canonicalPauliRealization G v)) := by
  rfl

/-- Reindexing a realization along an equivalence preserves `betaOfRealization`. -/
theorem betaOfRealization_comp_equiv {V W κ : Type*} [Fintype V] [Fintype W] [Fintype κ]
    (e : W ≃ V) (F : V → Matrix κ κ ℂ) :
    betaOfRealization (fun w ↦ F (e w)) = betaOfRealization F := by
  simp only [betaOfRealization]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨ρ, hρ, rfl⟩ <;> refine ⟨ρ, hρ, ?_⟩
  · exact (Equiv.sum_comp e fun v ↦ ((ρ * F v).trace).re ^ 2).symm
  · exact Equiv.sum_comp e fun v ↦ ((ρ * F v).trace).re ^ 2

/-- A positive semidefinite complex matrix with zero real trace is the zero matrix. -/
theorem posSemidef_eq_zero_of_trace_re_eq_zero {κ : Type*} [Fintype κ]
    {T : Matrix κ κ ℂ} (hT : T.PosSemidef) (htr : (T.trace).re = 0) : T = 0 := by
  classical
  have hdiag0 (x : κ) : T x x = 0 := by
    have hnn (y : κ) : 0 ≤ (T y y).re := (Complex.le_def.mp hT.diag_nonneg).1
    have him (y : κ) : (T y y).im = 0 := (Complex.le_def.mp hT.diag_nonneg).2.symm
    have hsum0 : ∑ y : κ, (T y y).re = 0 := by
      simpa [Matrix.trace, Complex.re_sum] using htr
    have hre0 : (T x x).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hsum0 x (Finset.mem_univ x)
    exact Complex.ext hre0 (him x)
  ext x y
  by_cases hxy : x = y
  · subst hxy
    exact hdiag0 x
  · by_cases hnz : T x y = 0
    · exact hnz
    · exfalso
      let c : ℂ := star (T x y) / (‖T x y‖ : ℂ)
      have hnpos : 0 < ‖T x y‖ := norm_pos_iff.mpr hnz
      have hcm : c * T x y = (‖T x y‖ : ℂ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          sq, mul_div_cancel_right₀ _ (by exact_mod_cast hnpos.ne')]
      have hscm : star c * T y x = (‖T x y‖ : ℂ) := by
        have hyx : T y x = star (T x y) := by
          have := congrFun (congrFun hT.isHermitian.eq y) x
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hyx, ← star_mul, mul_comm, hcm, Complex.star_def, Complex.conj_ofReal]
      let v : κ → ℂ := fun k ↦ if k = x then 1 else if k = y then -c else 0
      have hv0 := (Complex.le_def.mp (hT.dotProduct_mulVec_nonneg v)).1
      have hquad : star v ⬝ᵥ (T *ᵥ v) = -((2 * ‖T x y‖ : ℝ) : ℂ) := by
        have hmul (k : κ) : (T *ᵥ v) k = T k x - c * T k y := by
          simp only [Matrix.mulVec, dotProduct, v]
          rw [Finset.sum_eq_add x y hxy (fun m _ hm ↦ by simp [hm.1, hm.2])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [Ne.symm hxy]
          ring
        simp only [dotProduct, Pi.star_apply, hmul]
        rw [Finset.sum_eq_add x y hxy (fun m _ hm ↦ by simp [v, hm.1, hm.2])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [v, ↓reduceIte, ite_eq_right (Ne.symm hxy), star_one, one_mul, star_neg,
          hdiag0 x, hdiag0 y]
        calc (0 - c * T x y) + -star c * (T y x - c * 0)
            = -(c * T x y) - star c * T y x := by ring
          _ = -(‖T x y‖ : ℂ) - (‖T x y‖ : ℂ) := by rw [hcm, hscm]
          _ = -((2 * ‖T x y‖ : ℝ) : ℂ) := by push_cast; ring
      rw [hquad, Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at hv0
      linarith

/-- Every entry of a density matrix satisfies `‖ρ i j‖ ≤ 1`. -/
theorem norm_entry_le_one_of_isDensityMatrix {κ : Type*} [Fintype κ]
    {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) (i j : κ) : ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nonneg (k : κ) : 0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 := by
    have h := hρ.posSemidef.diag_nonneg (i := k)
    exact Complex.le_def.mp h |>.imp id Eq.symm
  have hdiag_le_one (k : κ) : (ρ k k).re ≤ 1 := by
    have hsum : ∑ m : κ, (ρ m m).re = 1 := by
      have htr := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, Complex.re_sum] using htr
    calc (ρ k k).re
        ≤ ∑ m : κ, (ρ m m).re :=
            Finset.single_le_sum (fun m _ ↦ (hdiag_nonneg m).1) (Finset.mem_univ k)
      _ = 1 := hsum
  by_cases hij : i = j
  · subst hij
    have hEq : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (hdiag_nonneg i).2
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiag_nonneg i).1]
    exact hdiag_le_one i
  · by_cases hzero : ρ i j = 0
    · simp [hzero]
    · let c : ℂ := star (ρ i j) / (‖ρ i j‖ : ℂ)
      have hnorm_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hzero
      have hc_mul : c * ρ i j = (‖ρ i j‖ : ℂ) := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          sq, mul_div_cancel_right₀ _ (by exact_mod_cast hnorm_pos.ne')]
      have hsc_mul : star c * ρ j i = (‖ρ i j‖ : ℂ) := by
        have hji : ρ j i = star (ρ i j) := by
          have := congrFun (congrFun hρ.posSemidef.isHermitian.eq j) i
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hji, ← star_mul, mul_comm, hc_mul, Complex.star_def, Complex.conj_ofReal]
      have hcc : star c * c = 1 := by
        dsimp only [c]
        rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
          div_mul_div_comm, Complex.mul_conj', sq,
          div_self (by exact_mod_cast mul_ne_zero hnorm_pos.ne' hnorm_pos.ne')]
      let x : κ → ℂ := fun k ↦ if k = i then 1 else if k = j then -c else 0
      have hpsd : (0 : ℂ) ≤ star x ⬝ᵥ (ρ *ᵥ x) := hρ.posSemidef.dotProduct_mulVec_nonneg x
      have hquad : star x ⬝ᵥ (ρ *ᵥ x) =
          ρ i i + ρ j j - ((2 * ‖ρ i j‖ : ℝ) : ℂ) := by
        have hmul (k : κ) : (ρ *ᵥ x) k = ρ k i - c * ρ k j := by
          simp only [Matrix.mulVec, dotProduct, x]
          rw [Finset.sum_eq_add i j hij (fun m _ hm ↦ by simp [hm.1, hm.2])
            (fun h ↦ absurd (Finset.mem_univ i) h) (fun h ↦ absurd (Finset.mem_univ j) h)]
          simp [Ne.symm hij]
          ring
        simp only [dotProduct, Pi.star_apply, hmul]
        rw [Finset.sum_eq_add i j hij (fun m _ hm ↦ by simp [x, hm.1, hm.2])
          (fun h ↦ absurd (Finset.mem_univ i) h) (fun h ↦ absurd (Finset.mem_univ j) h)]
        simp only [x, ↓reduceIte, ite_eq_right (Ne.symm hij), star_one, one_mul, star_neg]
        calc (ρ i i - c * ρ i j) + -star c * (ρ j i - c * ρ j j)
            = ρ i i + (star c * c) * ρ j j - c * ρ i j - star c * ρ j i := by ring
          _ = ρ i i + ρ j j - (‖ρ i j‖ : ℂ) - (‖ρ i j‖ : ℂ) := by
              rw [hcc, one_mul, hc_mul, hsc_mul]
          _ = ρ i i + ρ j j - ((2 * ‖ρ i j‖ : ℝ) : ℂ) := by push_cast; ring
      have hre := (Complex.le_def.mp hpsd).1
      rw [hquad, Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hre
      have hi1 := hdiag_le_one i
      have hj1 := hdiag_le_one j
      linarith

/-- The set of density matrices on a finite type `κ` is compact. -/
theorem isCompact_isDensityMatrix {κ : Type*} [Fintype κ] :
    IsCompact {ρ : Matrix κ κ ℂ | IsDensityMatrix ρ} := by
  let B : Set (Matrix κ κ ℂ) :=
    Set.pi Set.univ fun _ : κ ↦ Set.pi Set.univ fun _ : κ ↦ Metric.closedBall (0 : ℂ) 1
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hclosed_psd : IsClosed {ρ : Matrix κ κ ℂ | ρ.PosSemidef} := by
    have hEq : {ρ : Matrix κ κ ℂ | ρ.PosSemidef} =
        {ρ : Matrix κ κ ℂ | ρᴴ = ρ} ∩
          ⋂ x : κ → ℂ, {ρ : Matrix κ κ ℂ | 0 ≤ (star x ⬝ᵥ (ρ *ᵥ x)).re} := by
      ext ρ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨hH, hpos⟩
        exact ⟨hH.eq, fun x ↦ by
          have := (Complex.le_def.mp (hpos x)).1
          simpa using this⟩
      · rintro ⟨hH, hre⟩
        refine ⟨hH, fun x ↦ ?_⟩
        rw [Complex.le_def]
        refine ⟨by simpa using hre x, ?_⟩
        have hconj : star (star x ⬝ᵥ (ρ *ᵥ x)) = star x ⬝ᵥ (ρ *ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def]
          simp_rw [Finset.mul_sum, map_sum, map_mul, Complex.conj_conj]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji : (starRingEnd ℂ) (ρ j i) = ρ i j := by
            have := congrFun (congrFun hH i) j
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
          rw [hji]
          ring
        have him : (star x ⬝ᵥ (ρ *ᵥ x)).im = 0 := by
          rw [Complex.star_def, Complex.conj_eq_iff_im] at hconj
          exact hconj
        simp [him]
    rw [hEq]
    refine (isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun x ↦ isClosed_le
      continuous_const ?_)
    · change Continuous fun ρ : Matrix κ κ ℂ ↦ fun i j ↦ star (ρ j i)
      rw [continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro j
      fun_prop
    · change Continuous fun ρ : Matrix κ κ ℂ ↦
        (∑ i : κ, star (x i) * ∑ j : κ, ρ i j * x j).re
      fun_prop
  have hclosed : IsClosed {ρ : Matrix κ κ ℂ | IsDensityMatrix ρ} := by
    have hEq : {ρ : Matrix κ κ ℂ | IsDensityMatrix ρ} =
        {ρ : Matrix κ κ ℂ | ρ.PosSemidef} ∩ {ρ : Matrix κ κ ℂ | ρ.trace = 1} := by
      ext ρ
      exact ⟨fun h ↦ ⟨h.posSemidef, h.trace_eq_one⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [hEq]
    refine hclosed_psd.inter (isClosed_eq ?_ continuous_const)
    change Continuous fun ρ : Matrix κ κ ℂ ↦ ∑ i : κ, ρ i i
    fun_prop
  refine hB_compact.of_isClosed_subset hclosed fun ρ hρ i _ j _ ↦ ?_
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_entry_le_one_of_isDensityMatrix hρ i j

/-- The maximally mixed state `(|κ|⁻¹) • 1` is a density matrix on any nonempty finite `κ`. -/
theorem isDensityMatrix_maximallyMixed {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] :
    IsDensityMatrix (((Fintype.card κ : ℝ)⁻¹ : ℂ) • (1 : Matrix κ κ ℂ)) := by
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  refine ⟨?_, ?_⟩
  · have hc : (0 : ℂ) ≤ ((Fintype.card κ : ℝ)⁻¹ : ℂ) := by
      rw [← Complex.ofReal_inv]
      exact_mod_cast inv_nonneg.mpr hpos.le
    exact Matrix.PosSemidef.one.smul hc
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    exact_mod_cast inv_mul_cancel₀ hpos.ne'

/-- On any nonempty finite `κ`, the supremum `betaOfRealization A` is attained by a density
matrix. -/
theorem exists_isDensityMatrix_eq_betaOfRealization {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] (A : V → Matrix κ κ ℂ) :
    ∃ ρ : Matrix κ κ ℂ, IsDensityMatrix ρ ∧
      ∑ v : V, ((ρ * A v).trace).re ^ 2 = betaOfRealization A := by
  classical
  let D : Set (Matrix κ κ ℂ) := {ρ | IsDensityMatrix ρ}
  have hD_nonempty : D.Nonempty := ⟨_, isDensityMatrix_maximallyMixed⟩
  let f : Matrix κ κ ℂ → ℝ := fun ρ ↦ ∑ v : V, ((ρ * A v).trace).re ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    have htr (v : V) : Continuous fun ρ : Matrix κ κ ℂ ↦ ((ρ * A v).trace).re := by
      change Continuous fun ρ : Matrix κ κ ℂ ↦ (∑ i : κ, ∑ j : κ, ρ i j * A v j i).re
      fun_prop
    fun_prop
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_max⟩ := isCompact_isDensityMatrix.exists_isMaxOn hD_nonempty
    hf_cont.continuousOn
  refine ⟨ρ₀, hρ₀_mem, le_antisymm ?_ ?_⟩
  · refine le_csSup ⟨f ρ₀, ?_⟩ ⟨ρ₀, hρ₀_mem, rfl⟩
    rintro t ⟨ρ, hρ, rfl⟩
    exact hρ₀_max hρ
  · refine csSup_le ⟨f ρ₀, ρ₀, hρ₀_mem, rfl⟩ ?_
    rintro t ⟨ρ, hρ, rfl⟩
    exact hρ₀_max hρ

/-- Upper bound for `betaOfRealization`: every density matrix has
`∑ v, Re(tr(ρ A_v))^2 ≤ β(A)`. -/
theorem sum_sq_le_betaOfRealization {V κ : Type*} [Fintype V] [Fintype κ]
    (A : V → Matrix κ κ ℂ) {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ v : V, ((ρ * A v).trace).re ^ 2 ≤ betaOfRealization A := by
  have hne : Nonempty κ := by
    by_contra h
    have : IsEmpty κ := not_nonempty_iff.mp h
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.trace_eq_one] at htr
    exact one_ne_zero htr
  let f : Matrix κ κ ℂ → ℝ := fun τ ↦ ∑ v : V, ((τ * A v).trace).re ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    have htr (v : V) : Continuous fun τ : Matrix κ κ ℂ ↦ ((τ * A v).trace).re := by
      change Continuous fun τ : Matrix κ κ ℂ ↦ (∑ i : κ, ∑ j : κ, τ i j * A v j i).re
      fun_prop
    fun_prop
  have hbdd : BddAbove {t : ℝ | ∃ σ : Matrix κ κ ℂ, IsDensityMatrix σ ∧
      ∑ v : V, ((σ * A v).trace).re ^ 2 = t} := by
    obtain ⟨M, hM⟩ := (isCompact_isDensityMatrix.image hf_cont).bddAbove
    refine ⟨M, ?_⟩
    rintro u ⟨τ, hτ, rfl⟩
    exact hM ⟨τ, hτ, rfl⟩
  exact le_csSup hbdd ⟨ρ, hρ, rfl⟩

/-- Lower bound for `betaOfRealization`: if `∑ v, Re(tr(ρ A_v))^2 ≤ C` for all density matrices
`ρ`, then `betaOfRealization A ≤ C`. -/
theorem betaOfRealization_le {V κ : Type*} [Fintype V] [Fintype κ] [Nonempty κ]
    (A : V → Matrix κ κ ℂ) {C : ℝ}
    (hC : ∀ ρ : Matrix κ κ ℂ, IsDensityMatrix ρ → ∑ v : V, ((ρ * A v).trace).re ^ 2 ≤ C) :
    betaOfRealization A ≤ C := by
  obtain ⟨ρ₀, hρ₀, hEq⟩ := exists_isDensityMatrix_eq_betaOfRealization A
  rw [← hEq]
  exact hC ρ₀ hρ₀

end Realizations

/-! ### 2. Alternating Bilinear Form and Darboux Basis on `Fin N → Bool` -/

section DarbouxBasis

/-- The alternating `𝔽₂`-bilinear form `ω_G(u, v) = ∑_{i, j} u_i v_j G_{ij}` of a simple graph
`G` on `Fin N`. -/
noncomputable def graphForm {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N → Bool) : Bool := by
  classical
  exact ∑ i : Fin N, ∑ j : Fin N, (u i && v j && decide (G.Adj i j))

/-- Left additivity of `graphForm`. -/
theorem graphForm_add_left {N : ℕ} (G : SimpleGraph (Fin N)) (u₁ u₂ v : Fin N → Bool) :
    graphForm G (u₁ + u₂) v = graphForm G u₁ v + graphForm G u₂ v := by
  classical
  simp only [graphForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change ((u₁ i ^^ u₂ i) && v j && decide (G.Adj i j)) =
    ((u₁ i && v j && decide (G.Adj i j)) ^^ (u₂ i && v j && decide (G.Adj i j)))
  cases u₁ i <;> cases u₂ i <;> cases v j <;> cases decide (G.Adj i j) <;> rfl

/-- Symmetry of `graphForm` over `𝔽₂`. -/
theorem graphForm_comm {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N → Bool) :
    graphForm G u v = graphForm G v u := by
  classical
  simp only [graphForm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hadj : decide (G.Adj j i) = decide (G.Adj i j) := by simp [adj_comm]
  rw [hadj]
  cases u j <;> cases v i <;> cases decide (G.Adj i j) <;> rfl

/-- Right additivity of `graphForm`. -/
theorem graphForm_add_right {N : ℕ} (G : SimpleGraph (Fin N)) (u v₁ v₂ : Fin N → Bool) :
    graphForm G u (v₁ + v₂) = graphForm G u v₁ + graphForm G u v₂ := by
  rw [graphForm_comm, graphForm_add_left, graphForm_comm, graphForm_comm G v₂]

/-- Left vanishing of `graphForm` at `0`. -/
theorem graphForm_zero_left {N : ℕ} (G : SimpleGraph (Fin N)) (v : Fin N → Bool) :
    graphForm G 0 v = false := by
  classical
  have h0 (i : Fin N) : (0 : Fin N → Bool) i = false := rfl
  simp only [graphForm, h0, Bool.false_and]
  have hz : ∑ _ : Fin N, ∑ _ : Fin N, (0 : Bool) = (0 : Bool) := by simp
  exact hz

/-- Right vanishing of `graphForm` at `0`. -/
theorem graphForm_zero_right {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N → Bool) :
    graphForm G u 0 = false := by
  rw [graphForm_comm, graphForm_zero_left]

/-- Alternation of `graphForm`: `ω_G(u, u) = 0`. -/
theorem graphForm_self {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N → Bool) :
    graphForm G u u = false := by
  classical
  simp only [graphForm]
  have hterm (i j : Fin N) :
      (u i && u j && decide (G.Adj i j)) = (u j && u i && decide (G.Adj j i)) := by
    have hadj : decide (G.Adj j i) = decide (G.Adj i j) := by simp [adj_comm]
    rw [hadj]
    cases u i <;> cases u j <;> cases decide (G.Adj i j) <;> rfl
  let f (p : Fin N × Fin N) : Bool := u p.1 && u p.2 && decide (G.Adj p.1 p.2)
  have hsum : (∑ i : Fin N, ∑ j : Fin N, (u i && u j && decide (G.Adj i j))) =
      ∑ p : Fin N × Fin N, f p := (Fintype.sum_prod_type f).symm
  rw [hsum]
  have hsplit : (Finset.univ : Finset (Fin N × Fin N)) =
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) ∪
      ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.2 < p.1) ∪
        (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 = p.2)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rw [hsplit, Finset.sum_union, Finset.sum_union]
  · have hdiag :
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 = p.2), f p = (0 : Bool) := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      change (u p.1 && u p.2 && decide (G.Adj p.1 p.2)) = false
      simp [heq]
    have hgt :
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), f p =
          ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), f p := by
      refine Finset.sum_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩) (fun p _ ↦ ?_)
      · simpa using hp
      · exact hterm p.1 p.2
    rw [hdiag, add_zero, hgt]
    exact BooleanRing.add_self _
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hp1.ne hp2.symm
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2 with hlt | heq
    · exact lt_asymm hp1 hlt
    · exact hp1.ne heq

/-- Every additive subgroup `S ≤ (Fin N → Bool)` admits a Darboux spanning family `(p, q, z)` for
the alternating form `graphForm G`. -/
private theorem exists_darboux_subgroup {N : ℕ} (G : SimpleGraph (Fin N))
    (S : AddSubgroup (Fin N → Bool)) :
    ∃ (r s : ℕ) (p q : Fin r → Fin N → Bool) (z : Fin s → Fin N → Bool),
      (∀ k, p k ∈ S) ∧ (∀ k, q k ∈ S) ∧ (∀ j, z j ∈ S) ∧
      (∀ k l, graphForm G (p k) (q l) = decide (k = l)) ∧
      (∀ k l, graphForm G (p k) (p l) = false) ∧
      (∀ k l, graphForm G (q k) (q l) = false) ∧
      (∀ j, ∀ w ∈ S, graphForm G (z j) w = false) ∧
      (∀ w ∈ S, ∃ (a b : Fin r → Bool) (c : Fin s → Bool),
        w = (∑ k : Fin r, if a k then p k else 0) +
            (∑ k : Fin r, if b k then q k else 0) +
            (∑ j : Fin s, if c j then z j else 0)) := by
  classical
  induction hcard : Nat.card S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases htriv : ∀ x ∈ S, ∀ y ∈ S, graphForm G x y = false
    · let e : Fin (Nat.card S) ≃ S :=
        (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := S)).symm).symm
      refine ⟨0, Nat.card S, Fin.elim0, Fin.elim0, fun j ↦ (e j).1,
        fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun j ↦ (e j).2,
        fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
        fun j w hw ↦ htriv _ (e j).2 w hw, fun w hw ↦ ?_⟩
      refine ⟨Fin.elim0, Fin.elim0, fun j ↦ decide (j = e.symm ⟨w, hw⟩), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
      rw [Finset.sum_eq_single (e.symm ⟨w, hw⟩)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at htriv
      obtain ⟨x, hx, y, hy, hxy_ne⟩ := htriv
      have hxy : graphForm G x y = true := Bool.eq_true_of_not_eq_false hxy_ne
      let S' : AddSubgroup (Fin N → Bool) := {
        carrier := {w | w ∈ S ∧ graphForm G x w = false ∧ graphForm G y w = false}
        zero_mem' := ⟨S.zero_mem, graphForm_zero_right G x, graphForm_zero_right G y⟩
        add_mem' := fun {u v} ⟨huS, hux, huy⟩ ⟨hvS, hvx, hvy⟩ ↦
          ⟨S.add_mem huS hvS,
            by rw [graphForm_add_right, hux, hvx]; rfl,
            by rw [graphForm_add_right, huy, hvy]; rfl⟩
        neg_mem' := fun {u} hu ↦ by
          have hneg : -u = u := add_left_cancel (a := u) (by
            rw [add_neg_cancel, Cslib.BitString.add_self])
          simpa [hneg] using hu
      }
      have hS'_sub : (S' : Set (Fin N → Bool)) ⊆ (S : Set (Fin N → Bool)) := fun _ h ↦ h.1
      have hx_not : x ∉ S' := fun h ↦ by
        have hyx : graphForm G y x = true := by rw [graphForm_comm]; exact hxy
        exact Bool.noConfusion (hyx.symm.trans h.2.2)
      have hlt : Nat.card S' < n := by
        rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let fS' : Finset (Fin N → Bool) := Finset.univ.filter fun w ↦ w ∈ S'
        let fS : Finset (Fin N → Bool) := Finset.univ.filter fun w ↦ w ∈ S
        have hcard1 : Fintype.card S' = fS'.card := by
          rw [Fintype.card_of_subtype fS' fun w ↦ by simp [fS']]
        have hcard2 : Fintype.card S = fS.card := by
          rw [Fintype.card_of_subtype fS fun w ↦ by simp [fS]]
        rw [hcard1, hcard2]
        refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
        · simp only [fS', fS, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact hS'_sub hw
        · have hx_in : x ∈ fS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          have hx_in' := hsub hx_in
          simp only [fS', Finset.mem_filter, Finset.mem_univ, true_and] at hx_in'
          exact hx_not hx_in'
      obtain ⟨r', s, p', q', z, hp'S', hq'S', hzS', hpq', hpp', hqq', hz_orth, hspan'⟩ :=
        ih (Nat.card S') hlt S' rfl
      have hproj (w : Fin N → Bool) (hw : w ∈ S) :
          w + (if graphForm G y w then x else 0) + (if graphForm G x w then y else 0) ∈ S' := by
        let a0 : Bool := graphForm G y w
        let b0 : Bool := graphForm G x w
        refine ⟨S.add_mem (S.add_mem hw (by split_ifs <;> [exact hx; exact S.zero_mem]))
            (by split_ifs <;> [exact hy; exact S.zero_mem]), ?_, ?_⟩
        · rw [graphForm_add_right, graphForm_add_right]
          have hx0 : graphForm G x (if a0 then x else 0) = false := by
            split_ifs <;> [exact graphForm_self G x; exact graphForm_zero_right G x]
          have hxy0 : graphForm G x (if b0 then y else 0) = b0 := by
            cases hb : b0
            · simpa using graphForm_zero_right G x
            · simpa using hxy
          rw [hx0, hxy0]
          change b0 + 0 + b0 = 0
          rw [add_zero]
          exact BooleanRing.add_self b0
        · rw [graphForm_add_right, graphForm_add_right]
          have hyx0 : graphForm G y (if a0 then x else 0) = a0 := by
            cases ha : a0
            · simpa using graphForm_zero_right G y
            · simpa [graphForm_comm] using hxy
          have hy0 : graphForm G y (if b0 then y else 0) = false := by
            split_ifs <;> [exact graphForm_self G y; exact graphForm_zero_right G y]
          rw [hyx0, hy0]
          change a0 + a0 + 0 = 0
          rw [add_zero]
          exact BooleanRing.add_self a0
      refine ⟨r' + 1, s, Fin.cons x p', Fin.cons y q', z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.cases hx (fun k' ↦ (hp'S' k').1) k
      · intro k; refine Fin.cases hy (fun k' ↦ (hq'S' k').1) k
      · intro j; exact (hzS' j).1
      · intro k l
        refine Fin.cases ?_ (fun k' ↦ ?_) k <;> refine Fin.cases ?_ (fun l' ↦ ?_) l
        · simp [hxy]
        · simp [(hq'S' l').2.1, (Fin.succ_ne_zero l').symm]
        · simp [graphForm_comm, (hp'S' k').2.2]
        · simpa [Fin.succ_inj] using hpq' k' l'
      · intro k l
        refine Fin.cases ?_ (fun k' ↦ ?_) k <;> refine Fin.cases ?_ (fun l' ↦ ?_) l
        · exact graphForm_self G x
        · exact (hp'S' l').2.1
        · rw [graphForm_comm]; exact (hp'S' k').2.1
        · exact hpp' k' l'
      · intro k l
        refine Fin.cases ?_ (fun k' ↦ ?_) k <;> refine Fin.cases ?_ (fun l' ↦ ?_) l
        · exact graphForm_self G y
        · exact (hq'S' l').2.2
        · rw [graphForm_comm]; exact (hq'S' k').2.2
        · exact hqq' k' l'
      · intro j w hw
        let a0 : Bool := graphForm G y w
        let b0 : Bool := graphForm G x w
        let w' : Fin N → Bool := w + (if a0 then x else 0) + (if b0 then y else 0)
        have hw_eq : w = (if a0 then x else 0) + (if b0 then y else 0) + w' := by
          dsimp only [w']
          calc w = w + ((if a0 then x else 0) + (if a0 then x else 0)) +
                  ((if b0 then y else 0) + (if b0 then y else 0)) := by
                simp [Cslib.BitString.add_self]
            _ = (if a0 then x else 0) + (if b0 then y else 0) +
                  (w + (if a0 then x else 0) + (if b0 then y else 0)) := by abel
        rw [hw_eq, graphForm_add_right, graphForm_add_right]
        have hzx : graphForm G (z j) (if a0 then x else 0) = false := by
          split_ifs
          · rw [graphForm_comm]; exact (hzS' j).2.1
          · exact graphForm_zero_right G _
        have hzy : graphForm G (z j) (if b0 then y else 0) = false := by
          split_ifs
          · rw [graphForm_comm]; exact (hzS' j).2.2
          · exact graphForm_zero_right G _
        rw [hzx, hzy, hz_orth j w' (hproj w hw)]
        rfl
      · intro w hw
        let a0 : Bool := graphForm G y w
        let b0 : Bool := graphForm G x w
        let w' : Fin N → Bool := w + (if a0 then x else 0) + (if b0 then y else 0)
        obtain ⟨a', b', c, hw'_eq⟩ := hspan' w' (hproj w hw)
        refine ⟨Fin.cons a0 a', Fin.cons b0 b', c, ?_⟩
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hw_eq : w = (if a0 then x else 0) + (if b0 then y else 0) + w' := by
          dsimp only [w']
          calc w = w + ((if a0 then x else 0) + (if a0 then x else 0)) +
                  ((if b0 then y else 0) + (if b0 then y else 0)) := by
                simp [Cslib.BitString.add_self]
            _ = (if a0 then x else 0) + (if b0 then y else 0) +
                  (w + (if a0 then x else 0) + (if b0 then y else 0)) := by abel
        rw [hw_eq, hw'_eq]
        abel

/-- Full-space Darboux spanning family for `(Fin N → Bool, graphForm G)`. -/
theorem exists_darboux_basis {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ (r s : ℕ) (p q : Fin r → Fin N → Bool) (z : Fin s → Fin N → Bool),
      (∀ k l, graphForm G (p k) (q l) = decide (k = l)) ∧
      (∀ k l, graphForm G (p k) (p l) = false) ∧
      (∀ k l, graphForm G (q k) (q l) = false) ∧
      (∀ j u, graphForm G (z j) u = false) ∧
      (∀ u : Fin N → Bool, ∃ (a b : Fin r → Bool) (c : Fin s → Bool),
        u = (∑ k : Fin r, if a k then p k else 0) +
            (∑ k : Fin r, if b k then q k else 0) +
            (∑ j : Fin s, if c j then z j else 0)) := by
  obtain ⟨r, s, p, q, z, _, _, _, hpq, hpp, hqq, hz, hspan⟩ :=
    exists_darboux_subgroup G (⊤ : AddSubgroup (Fin N → Bool))
  exact ⟨r, s, p, q, z, hpq, hpp, hqq, fun j u ↦ hz j u trivial, fun u ↦ hspan u trivial⟩

end DarbouxBasis

/-! ### 3. Universal Ordered Products and Commutation Algebra -/

section OrderedProducts

private noncomputable def listProd {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin N → Matrix κ κ ℂ) (u : Fin N → Bool) : List (Fin N) → Matrix κ κ ℂ
  | [] => 1
  | i :: l => if u i then A i * listProd A u l else listProd A u l

private noncomputable def listPhase {N : ℕ} (G : SimpleGraph (Fin N)) (u : Fin N → Bool) :
    List (Fin N) → ℕ
  | [] => 0
  | i :: l =>
      let _ := Classical.decRel G.Adj
      listPhase G u l + if u i then l.countP (fun j ↦ u j && decide (G.Adj i j)) else 0

private noncomputable def listMulCount {N : ℕ} (G : SimpleGraph (Fin N))
    (u v : Fin N → Bool) : List (Fin N) → ℕ
  | [] => 0
  | i :: l =>
      let _ := Classical.decRel G.Adj
      listMulCount G u v l + if v i then l.countP (fun j ↦ u j && decide (G.Adj i j)) else 0

private lemma mul_listProd_comm {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) (i : Fin N) (l : List (Fin N)) :
    let _ := Classical.decRel G.Adj
    A i * listProd A u l =
      ((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) • (listProd A u l * A i) := by
  classical
  induction l with
  | nil => simp [listProd]
  | cons j l ih =>
    simp only [listProd, List.countP_cons]
    by_cases huj : u j = true
    · simp only [huj, ↓reduceIte, Bool.true_and]
      by_cases hadj : G.Adj i j
      · rw [← Matrix.mul_assoc, hA.anticomm_of_adj hadj, Matrix.neg_mul, Matrix.mul_assoc, ih,
          Matrix.mul_smul, ← neg_smul, ← Matrix.mul_assoc]
        simp [hadj, pow_succ]
      · rw [← Matrix.mul_assoc, hA.comm_of_not_adj hadj, Matrix.mul_assoc, ih, Matrix.mul_smul,
          ← Matrix.mul_assoc]
        simp [hadj]
    · have huf : u j = false := Bool.eq_false_iff.mpr huj
      simpa [huf] using ih

private lemma listProd_mul_comm {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) (i : Fin N) (l : List (Fin N)) :
    let _ := Classical.decRel G.Adj
    listProd A u l * A i =
      ((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) • (A i * listProd A u l) := by
  intro _
  rw [mul_listProd_comm hA u i l, smul_smul, ← pow_add, ← two_mul, pow_mul,
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]

private lemma conjTranspose_listProd {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) (l : List (Fin N)) :
    (listProd A u l)ᴴ = ((-1 : ℂ) ^ listPhase G u l) • listProd A u l := by
  classical
  induction l with
  | nil => simp [listProd, listPhase]
  | cons i l ih =>
    simp only [listProd, listPhase]
    by_cases hui : u i = true
    · simp only [hui, ↓reduceIte]
      rw [conjTranspose_mul, ih, (hA.isHermitian i).eq, Matrix.smul_mul,
        listProd_mul_comm hA u i l, smul_smul, ← pow_add]
    · have huf : u i = false := Bool.eq_false_iff.mpr hui
      simpa [huf] using ih

private lemma listProd_mul_self {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) (l : List (Fin N)) :
    listProd A u l * listProd A u l = ((-1 : ℂ) ^ listPhase G u l) • 1 := by
  classical
  induction l with
  | nil => simp [listProd, listPhase]
  | cons i l ih =>
    simp only [listProd, listPhase]
    by_cases hui : u i = true
    · simp only [hui, ↓reduceIte]
      calc (A i * listProd A u l) * (A i * listProd A u l)
          = A i * (listProd A u l * A i) * listProd A u l := by simp only [Matrix.mul_assoc]
        _ = A i * (((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) •
              (A i * listProd A u l)) * listProd A u l := by rw [listProd_mul_comm hA u i l]
        _ = ((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) •
              ((A i * A i) * (listProd A u l * listProd A u l)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (listPhase G u l +
              l.countP fun j ↦ u j && decide (G.Adj i j))) • 1 := by
            rw [hA.mul_self i, Matrix.one_mul, ih, smul_smul, ← pow_add, add_comm]
    · have huf : u i = false := Bool.eq_false_iff.mpr hui
      simpa [huf] using ih

private lemma listProd_mul_listProd {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u v : Fin N → Bool) (l : List (Fin N)) :
    listProd A u l * listProd A v l =
      ((-1 : ℂ) ^ listMulCount G u v l) • listProd A (u + v) l := by
  classical
  induction l with
  | nil => simp [listProd, listMulCount]
  | cons i l ih =>
    simp only [listProd, listMulCount]
    have hcomm' := listProd_mul_comm hA u i l
    cases hui : u i <;> cases hvi : v i
    · have hadd : (u + v) i = false := by simp [Pi.add_apply, hui, hvi]; rfl
      simpa [hadd] using ih
    · have hadd : (u + v) i = true := by simp [Pi.add_apply, hui, hvi]; rfl
      simp only [hadd, ↓reduceIte, Bool.false_eq_true]
      calc listProd A u l * (A i * listProd A v l)
          = (listProd A u l * A i) * listProd A v l := (Matrix.mul_assoc _ _ _).symm
        _ = ((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) •
              (A i * (listProd A u l * listProd A v l)) := by
            rw [hcomm', Matrix.smul_mul, Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (listMulCount G u v l +
              l.countP fun j ↦ u j && decide (G.Adj i j))) •
              (A i * listProd A (u + v) l) := by
            rw [ih, Matrix.mul_smul, smul_smul, ← pow_add, add_comm]
    · have hadd : (u + v) i = true := by simp [Pi.add_apply, hui, hvi]; rfl
      simp only [hadd, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [Matrix.mul_assoc, ih, Matrix.mul_smul]
    · have hadd : (u + v) i = false := by simp [Pi.add_apply, hui, hvi]; rfl
      simp only [hadd, ↓reduceIte, Bool.false_eq_true]
      calc (A i * listProd A u l) * (A i * listProd A v l)
          = A i * (listProd A u l * A i) * listProd A v l := by simp only [Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (l.countP fun j ↦ u j && decide (G.Adj i j))) •
              ((A i * A i) * (listProd A u l * listProd A v l)) := by
            rw [hcomm', Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (listMulCount G u v l +
              l.countP fun j ↦ u j && decide (G.Adj i j))) • listProd A (u + v) l := by
            rw [hA.mul_self i, Matrix.one_mul, ih, smul_smul, ← pow_add, add_comm]

private lemma listProd_zero {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin N → Matrix κ κ ℂ) (l : List (Fin N)) : listProd A 0 l = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [listProd] using ih

private lemma listPhase_zero {N : ℕ} (G : SimpleGraph (Fin N)) (l : List (Fin N)) :
    listPhase G 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa [listPhase] using ih

private lemma listProd_single {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Fin N → Matrix κ κ ℂ) (i : Fin N) (l : List (Fin N)) (hl : l.Nodup) :
    listProd A (Pi.single i true) l = if i ∈ l then A i else 1 := by
  induction l with
  | nil => simp [listProd]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [listProd, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, ↓reduceIte, true_or]
      rw [ih hl.2, ite_eq_right hl.1, Matrix.mul_one]
    · have hzero : (Pi.single i true : Fin N → Bool) j = false := by
        rw [Pi.single_eq_of_ne hji]; rfl
      simp only [hzero, Bool.false_eq_true, ↓reduceIte, Ne.symm hji, false_or]
      exact ih hl.2

private lemma listPhase_single {N : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N)
    (l : List (Fin N)) (hl : l.Nodup) :
    listPhase G (Pi.single i true) l = 0 := by
  classical
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [listPhase]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, ↓reduceIte, ih hl.2, zero_add]
      rw [List.countP_eq_zero]
      intro k hk
      have hne : k ≠ j := fun h ↦ hl.1 (h ▸ hk)
      have hzero : (Pi.single j true : Fin N → Bool) k = false := by
        rw [Pi.single_eq_of_ne hne]; rfl
      simp [hzero]
    · have hzero : (Pi.single i true : Fin N → Bool) j = false := by
        rw [Pi.single_eq_of_ne hji]; rfl
      simp only [hzero, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih hl.2

/-- The canonical Hermitian involution `hermWord G A u = i^{phase(u)} ∏_{k : u k} A_k` associated
with `u : Fin N → Bool` in any anticommutation realization `A` of `G`. -/
noncomputable def hermWord {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph (Fin N)) (A : Fin N → Matrix κ κ ℂ) (u : Fin N → Bool) : Matrix κ κ ℂ :=
  Complex.I ^ listPhase G u (List.finRange N) • listProd A u (List.finRange N)

/-- Universal unit-modulus phase constant for `hermWord G A u * hermWord G A v`. -/
noncomputable def wordMulPhase {N : ℕ} (G : SimpleGraph (Fin N))
    (u v : Fin N → Bool) : ℂ :=
  Complex.I ^ listPhase G u (List.finRange N) *
  Complex.I ^ listPhase G v (List.finRange N) *
  (-1 : ℂ) ^ listMulCount G u v (List.finRange N) *
  (-Complex.I) ^ listPhase G (u + v) (List.finRange N)

/-- `wordMulPhase G u v` has unit modulus. -/
theorem norm_wordMulPhase {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N → Bool) :
    ‖wordMulPhase G u v‖ = 1 := by
  simp [wordMulPhase]

/-- Every `hermWord G A u` is Hermitian. -/
theorem isHermitian_hermWord {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) : (hermWord G A u).IsHermitian := by
  rw [IsHermitian, hermWord, conjTranspose_smul, conjTranspose_listProd hA, smul_smul]
  congr 1
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  simp

/-- Every `hermWord G A u` squares to `1`. -/
theorem hermWord_mul_self {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u : Fin N → Bool) : hermWord G A u * hermWord G A u = 1 := by
  rw [hermWord, Matrix.smul_mul, Matrix.mul_smul, smul_smul, listProd_mul_self hA, smul_smul,
    ← mul_pow, ← mul_pow]
  have h1 : Complex.I * Complex.I * (-1 : ℂ) = 1 := by rw [Complex.I_mul_I]; ring
  rw [h1, one_pow, one_smul]

/-- `hermWord G A 0 = 1`. -/
theorem hermWord_zero {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph (Fin N)) (A : Fin N → Matrix κ κ ℂ) : hermWord G A 0 = 1 := by
  simp [hermWord, listPhase_zero, listProd_zero]

/-- `hermWord G A (Pi.single i true) = A i`. -/
theorem hermWord_single {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : SimpleGraph (Fin N)) (A : Fin N → Matrix κ κ ℂ) (i : Fin N) :
    hermWord G A (Pi.single i true) = A i := by
  simp [hermWord, listPhase_single G i _ (List.nodup_finRange N),
    listProd_single A i _ (List.nodup_finRange N)]

/-- Multiplication law for `hermWord` with universal phase `wordMulPhase G u v`. -/
theorem hermWord_mul_eq {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u v : Fin N → Bool) :
    hermWord G A u * hermWord G A v = wordMulPhase G u v • hermWord G A (u + v) := by
  rw [hermWord, hermWord, hermWord, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    listProd_mul_listProd hA, smul_smul, smul_smul, wordMulPhase]
  congr 1
  have hinv : (-Complex.I) ^ listPhase G (u + v) (List.finRange N) *
      Complex.I ^ listPhase G (u + v) (List.finRange N) = 1 := by
    rw [← mul_pow]
    have h1 : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [h1, one_pow]
  calc Complex.I ^ listPhase G u (List.finRange N) *
        Complex.I ^ listPhase G v (List.finRange N) *
        (-1 : ℂ) ^ listMulCount G u v (List.finRange N)
      = Complex.I ^ listPhase G u (List.finRange N) *
        Complex.I ^ listPhase G v (List.finRange N) *
        (-1 : ℂ) ^ listMulCount G u v (List.finRange N) * 1 := (mul_one _).symm
    _ = Complex.I ^ listPhase G u (List.finRange N) *
        Complex.I ^ listPhase G v (List.finRange N) *
        (-1 : ℂ) ^ listMulCount G u v (List.finRange N) *
        ((-Complex.I) ^ listPhase G (u + v) (List.finRange N) *
          Complex.I ^ listPhase G (u + v) (List.finRange N)) := by rw [hinv]
    _ = _ := by ring

private lemma neg_one_pow_countP_eq_signVal {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (p : α → Bool) :
    ((-1 : ℂ) ^ l.countP p) = (signVal (∑ x ∈ l.toFinset, p x) : ℂ) := by
  induction l with
  | nil =>
    simp only [List.countP_nil, pow_zero, List.toFinset_nil, Finset.sum_empty]
    exact_mod_cast signVal_false.symm
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hl.1),
      show p a + ∑ x ∈ l.toFinset, p x = (p a ^^ ∑ x ∈ l.toFinset, p x) from rfl,
      signVal_xor]
    push_cast
    rw [← ih hl.2]
    cases hpa : p a
    · simp
    · simp [pow_succ']

private lemma listMulCount_add_comm_parity {N : ℕ} (G : SimpleGraph (Fin N))
    (u v : Fin N → Bool) :
    ((-1 : ℂ) ^ listMulCount G u v (List.finRange N)) *
      ((-1 : ℂ) ^ listMulCount G v u (List.finRange N)) =
      (signVal (graphForm G u v) : ℂ) := by
  classical
  have haux (l : List (Fin N)) (hl : l.Nodup) :
      ((-1 : ℂ) ^ listMulCount G u v l) * ((-1 : ℂ) ^ listMulCount G v u l) =
        (signVal (∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset,
          (u i && v j && decide (G.Adj i j))) : ℂ) := by
    induction l with
    | nil =>
      simp only [listMulCount, pow_zero, mul_one, List.toFinset_nil, Finset.sum_empty]
      exact_mod_cast signVal_false.symm
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      have ha_not : a ∉ l.toFinset := by simpa using hl.1
      simp only [listMulCount, List.toFinset_cons]
      rw [Finset.sum_insert ha_not]
      have hsplit :
          (∑ j ∈ insert a l.toFinset, (u a && v j && decide (G.Adj a j))) +
            ∑ i ∈ l.toFinset, ∑ j ∈ insert a l.toFinset, (u i && v j && decide (G.Adj i j)) =
          (∑ j ∈ l.toFinset, (u a && v j && decide (G.Adj a j))) +
            (∑ i ∈ l.toFinset, (u i && v a && decide (G.Adj i a))) +
            ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, (u i && v j && decide (G.Adj i j)) := by
        rw [Finset.sum_insert ha_not]
        have hdiag : (u a && v a && decide (G.Adj a a)) = (0 : Bool) := by
          change (u a && v a && decide (G.Adj a a)) = false
          simp
        rw [hdiag, zero_add]
        have hinner :
            ∑ i ∈ l.toFinset, ∑ j ∈ insert a l.toFinset, (u i && v j && decide (G.Adj i j)) =
              (∑ i ∈ l.toFinset, (u i && v a && decide (G.Adj i a))) +
                ∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, (u i && v j && decide (G.Adj i j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_insert ha_not
        rw [hinner, add_assoc]
      rw [hsplit]
      have hxor1 : ∀ x y : Bool, (signVal (x + y) : ℂ) = signVal x * signVal y := fun x y ↦ by
        exact_mod_cast signVal_xor x y
      rw [hxor1, hxor1, ← ih hl.2]
      have h1 :
          ((-1 : ℂ) ^ if v a then l.countP (fun j ↦ u j && decide (G.Adj a j)) else 0) =
            (signVal (∑ i ∈ l.toFinset, (u i && v a && decide (G.Adj i a))) : ℂ) := by
        cases hva : v a
        · have hz : ∑ i ∈ l.toFinset, (u i && false && decide (G.Adj i a)) = (0 : Bool) :=
            Finset.sum_eq_zero fun i _ ↦ by simp; rfl
          rw [hz]
          simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
          exact_mod_cast signVal_false.symm
        · simp only [↓reduceIte, neg_one_pow_countP_eq_signVal l hl.2]
          congr 2
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have : decide (G.Adj i a) = decide (G.Adj a i) := by simp [adj_comm]
          simp [this]
      have h2 :
          ((-1 : ℂ) ^ if u a then l.countP (fun j ↦ v j && decide (G.Adj a j)) else 0) =
            (signVal (∑ j ∈ l.toFinset, (u a && v j && decide (G.Adj a j))) : ℂ) := by
        cases hua : u a
        · have hz : ∑ j ∈ l.toFinset, (false && v j && decide (G.Adj a j)) = (0 : Bool) :=
            Finset.sum_eq_zero fun j _ ↦ by simp; rfl
          rw [hz]
          simp only [Bool.false_eq_true, ↓reduceIte, pow_zero]
          exact_mod_cast signVal_false.symm
        · simp only [↓reduceIte, neg_one_pow_countP_eq_signVal l hl.2, Bool.true_and]
      rw [← h1, ← h2, pow_add, pow_add]
      ring
  have hfin : (List.finRange N).toFinset = Finset.univ := by
    ext i; simp
  simpa [graphForm, hfin] using haux (List.finRange N) (List.nodup_finRange N)

/-- Commutation law for `hermWord`: `hermWord G A u * hermWord G A v = (-1)^{ω_G(u, v)} ...`. -/
theorem hermWord_comm_law {N : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph (Fin N)} {A : Fin N → Matrix κ κ ℂ} (hA : IsAnticommRealization G A)
    (u v : Fin N → Bool) :
    hermWord G A u * hermWord G A v =
      (signVal (graphForm G u v) : ℂ) • (hermWord G A v * hermWord G A u) := by
  rw [hermWord_mul_eq hA u v, hermWord_mul_eq hA v u, smul_smul, add_comm v u]
  congr 1
  dsimp only [wordMulPhase]
  rw [add_comm v u, ← listMulCount_add_comm_parity G u v]
  have hsq : (-1 : ℂ) ^ listMulCount G v u (List.finRange N) *
      (-1 : ℂ) ^ listMulCount G v u (List.finRange N) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
  calc Complex.I ^ listPhase G u (List.finRange N) *
        Complex.I ^ listPhase G v (List.finRange N) *
        (-1 : ℂ) ^ listMulCount G u v (List.finRange N) *
        (-Complex.I) ^ listPhase G (u + v) (List.finRange N)
      = Complex.I ^ listPhase G u (List.finRange N) *
        Complex.I ^ listPhase G v (List.finRange N) *
        (-1 : ℂ) ^ listMulCount G u v (List.finRange N) *
        ((-1 : ℂ) ^ listMulCount G v u (List.finRange N) *
          (-1 : ℂ) ^ listMulCount G v u (List.finRange N)) *
        (-Complex.I) ^ listPhase G (u + v) (List.finRange N) := by rw [hsq, mul_one]
    _ = _ := by ring

end OrderedProducts

end Papers.arxiv_2608_20113
