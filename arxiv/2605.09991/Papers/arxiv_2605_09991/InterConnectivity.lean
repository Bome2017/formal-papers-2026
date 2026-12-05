module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_2605_09991.Defs
public import Papers.arxiv_2605_09991.IntraRot
public import Papers.arxiv_2605_09991.IntraSignum

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Connected.CardComponents
import Mathlib.Topology.Order.Compact
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Inter-Optimizer Connectivity in the Large-Width Regime (`arXiv:2605.09991v1`)

Critical fitting regularization, large-width intra-connectivity regimes for Frobenius/spectral
norms and for entrywise max norm via polyhedral cone generators, and the large-width
inter-optimizer connectivity phase transition for Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
Yiqi Jiang, and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to Muon*
(`arXiv:2605.09991v1`), formalized under standard Lean axioms.

## Main declarations

- `critFitReg`, `appxlem2_regcrit_fit`: critical regularization for zero-loss fitting.
- `appxprop7_regime_FOP`, `appxprop7_regime_FOP_intra`: connected `(m, λ)` regime for
  `frobRegNorm` and `opRegNorm`.
- `polyRelaxSet`, `signumPolyBound`, `critSignumReg`, `appxprop8_signum_reg`,
  `prop9_nontrivial_l1`, `prop9_nontrivial_l1_intra`: polyhedral relaxation bound and connected
  `(m, λ)` regime for `maxRegNorm`.
- `regMinWidth`, `regCritLam`, `interCritLam`, `thm_inter_connectivity_overlap`,
  `thm_inter_connectivity_overlap_loss`, `thm_inter_connectivity_disjoint`,
  `thm_inter_connectivity_disjoint_loss`: overlap connectivity and sharp `λ₂*(λ₁)` phase
  transition between one and two connected components.

## Source correspondence

- `neurips_2026.tex`, `\label{Appxlem2: regcrit_fit}`
  (lines 1376–1393), `\label{appxprop7:regime_FOP}` (lines 1395–1404),
  `\label{AppxProp8:Signum_reg}` (lines 1406–1515), `\label{prop9:nontrivial_l1}`
  (lines 1517–1525), `\label{thm:inter-connectivity}` (lines 592–599) and
  `\label{appxthm:inter-connectivity}` (lines 1527–1555).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09991

open Set
open scoped Matrix

/-! ### 1. Critical Regularization for Perfect Fit and F/Op Regime -/

section CriticalFit

/-- Critical regularization `λ_f*(m) = 1 / inf_{(XW)_+ α = y} R(W, α)` for perfect fitting. -/
@[expose] noncomputable def critFitReg {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ)
    (y : ιN → ℝ) (m : ℕ) (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) : ℝ :=
  1 / sInf (R '' zeroLossSet X y m)

/-- Definitional expansion of `critFitReg`. -/
theorem critFitReg_def {ιN ιD : Type*} [Fintype ιD] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (m : ℕ) (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) :
    critFitReg X y m R = 1 / sInf (R '' zeroLossSet X y m) := rfl

private lemma regNorm_continuous {ιD : Type*} [Fintype ιD] {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) : Continuous R := by
  rcases hR with rfl | rfl | rfl
  exacts [continuous_frobRegNorm, continuous_maxRegNorm, continuous_opRegNorm]

private lemma regNorm_nonneg {ιD : Type*} [Fintype ιD] {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm)
    (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) : 0 ≤ R p := by
  rcases hR with rfl | rfl | rfl
  exacts [frobRegNorm_nonneg p, maxRegNorm_nonneg p, opRegNorm_nonneg p]

private lemma regNorm_pos_of_mem_zeroLossSet {ιN ιD : Type*} [Fintype ιD]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hp : p ∈ zeroLossSet X y m) : 0 < R p := by
  refine lt_of_le_of_ne (regNorm_nonneg hR p) (fun h0 ↦ hy ?_)
  have h2 : p.2 = 0 := by
    rcases hR with rfl | rfl | rfl
    · rw [frobRegNorm_def] at h0
      exact vecTwoNorm_eq_zero_iff.mp
        (le_antisymm (le_trans (le_max_right _ _) h0.symm.le) (vecTwoNorm_nonneg p.2))
    · rw [maxRegNorm_def] at h0; rw [← norm_eq_zero, ← vecInfNorm_def]
      exact le_antisymm (le_trans (le_max_right _ _) h0.symm.le) (vecInfNorm_nonneg p.2)
    · rw [opRegNorm_def] at h0
      exact vecTwoNorm_eq_zero_iff.mp
        (le_antisymm (le_trans (le_max_right _ _) h0.symm.le) (vecTwoNorm_nonneg p.2))
  rw [mem_zeroLossSet_iff] at hp; rw [← hp, h2]
  ext i; simp [twoLayerReLU_apply]

private lemma exists_mem_zeroLossSet_of_realizable {ιN ιD : Type*} [Fintype ιD]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {m : ℕ} (hreal : TwoLayerRealizable X y m) :
    ∃ A, A ∈ zeroLossSet X y m := by
  rw [twoLayerRealizable_def] at hreal; rcases hreal with ⟨m₀, hm₀, W₀, α₀, hfit⟩
  let Wpad : Matrix ιD (Fin m) ℝ := Matrix.of fun i j ↦
    if hj : j.1 < m₀ then W₀ i ⟨j.1, hj⟩ else 0
  let αpad : Fin m → ℝ := fun j ↦ if hj : j.1 < m₀ then α₀ ⟨j.1, hj⟩ else 0
  refine ⟨(Wpad, αpad), (mem_zeroLossSet_iff).mpr ?_⟩
  rw [← hfit]; ext i; simp only [twoLayerReLU_eq_sum_col]
  have hsum : ∀ j : Fin m, (if hj : j.1 < m₀ then
      relu ((X *ᵥ weightCol W₀ ⟨j.1, hj⟩) i) * α₀ ⟨j.1, hj⟩ else 0) =
      relu ((X *ᵥ weightCol Wpad j) i) * αpad j := fun j ↦ by
    by_cases hj : j.1 < m₀
    · rw [show weightCol Wpad j = weightCol W₀ ⟨j.1, hj⟩ from by ext k; simp [Wpad, hj]]
      simp [hj, αpad]
    · simp [hj, αpad]
  simp_rw [← hsum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm₀)))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm₀ h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  · intro j _ hjmem
    have hnot : ¬ j.1 < m₀ := fun hlt ↦ hjmem (Finset.mem_image.mpr
      ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

private lemma exists_min_on_zeroLossSet {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m) :
    ∃ A ∈ zeroLossSet X y m, IsMinOn R (zeroLossSet X y m) A ∧
      R A = 1 / critFitReg X y m R ∧ 0 < critFitReg X y m R := by
  obtain ⟨A₀, hA₀⟩ := exists_mem_zeroLossSet_of_realizable hreal
  let K := twoLayerRegSolSet X y R (1 / R A₀)
  have hK_cpt : IsCompact K := isCompact_twoLayerRegSolSet X y (by tauto) (1 / R A₀)
  have hA₀K : A₀ ∈ K := (mem_twoLayerRegSolSet_iff).mpr
    ⟨(mem_zeroLossSet_iff).mp hA₀, by rw [one_div_one_div]⟩
  obtain ⟨A, hAK, hAmin⟩ := hK_cpt.exists_isMinOn ⟨A₀, hA₀K⟩ (regNorm_continuous hR).continuousOn
  have hAK' := (mem_twoLayerRegSolSet_iff).mp hAK
  have hAZ : A ∈ zeroLossSet X y m := (mem_zeroLossSet_iff).mpr hAK'.1
  have hminZ : IsMinOn R (zeroLossSet X y m) A := fun B hBZ ↦ by
    by_cases hBC : R B ≤ R A₀
    · exact hAmin ((mem_twoLayerRegSolSet_iff).mpr ⟨(mem_zeroLossSet_iff).mp hBZ, by
        rwa [one_div_one_div]⟩)
    · exact le_trans (by simpa [one_div_one_div] using hAK'.2) (le_of_not_ge hBC)
  have hleast : IsLeast (R '' zeroLossSet X y m) (R A) :=
    ⟨⟨A, hAZ, rfl⟩, fun _ ⟨B, hBZ, hB⟩ ↦ hB ▸ hminZ hBZ⟩
  have hcrit : critFitReg X y m R = 1 / R A := by rw [critFitReg_def, hleast.csInf_eq]
  have hRA_pos : 0 < R A := regNorm_pos_of_mem_zeroLossSet hR hy hAZ
  exact ⟨A, hAZ, hminZ, by rw [hcrit, one_div_one_div],
    by rw [hcrit]; exact one_div_pos.mpr hRA_pos⟩

/-- Under `TwoLayerRealizable X y m` and `y ≠ 0`, `critFitReg X y m R` is strictly positive,
attained on `zeroLossSet X y m`, and for `0 < lam`, `twoLayerRegSolSet X y R lam` is nonempty iff
`lam ≤ critFitReg X y m R`. -/
theorem appxlem2_regcrit_fit {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m) (lam : ℝ) (hlam : 0 < lam) :
    0 < critFitReg X y m R ∧
      (∃ A ∈ zeroLossSet X y m, IsMinOn R (zeroLossSet X y m) A ∧
        R A = 1 / critFitReg X y m R) ∧
      ((twoLayerRegSolSet X y R lam).Nonempty ↔ lam ≤ critFitReg X y m R) := by
  obtain ⟨A, hAZ, hAmin, hRA, hcrit_pos⟩ := exists_min_on_zeroLossSet X y hR hy hreal
  refine ⟨hcrit_pos, ⟨A, hAZ, hAmin, hRA⟩, ⟨fun ⟨B, hB⟩ ↦ ?_, fun hle ↦ ?_⟩⟩
  · rw [mem_twoLayerRegSolSet_iff] at hB
    exact (one_div_le_one_div hcrit_pos hlam).mp
      (hRA ▸ (hAmin ((mem_zeroLossSet_iff).mpr hB.1)).trans hB.2)
  · refine ⟨A, (mem_twoLayerRegSolSet_iff).mpr ⟨(mem_zeroLossSet_iff).mp hAZ, ?_⟩⟩
    rw [hRA]; exact one_div_le_one_div_of_le hlam hle

/-- For `R ∈ {frobRegNorm, opRegNorm}`, when `4 * patternCount X ≤ m` and
`0 < lam ≤ critFitReg X y m R`, `twoLayerRegSolSet X y R lam` is nonempty and connected. -/
theorem appxprop7_regime_FOP {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = frobRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (hm : 4 * patternCount X ≤ m) (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ critFitReg X y m R) :
    IsConnected (twoLayerRegSolSet X y R lam) :=
  ⟨(appxlem2_regcrit_fit X y R (hR.elim Or.inl (Or.inr ∘ Or.inr)) hy hreal lam hlam0).2.2.mpr
    hlam, isPreconnected_twoLayerRegSolSet_of_ge X y R hR lam hm⟩

/-- Faithfulness-loss version of `appxprop7_regime_FOP` yielding `IsIntraConnected`. -/
theorem appxprop7_regime_FOP_intra {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = frobRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (L : (ιN → ℝ) → (ιN → ℝ) → ℝ) (hL_nonneg : ∀ a b, 0 ≤ L a b)
    (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    (hm : 4 * patternCount X ≤ m) (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ critFitReg X y m R) :
    IsIntraConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam := by
  rw [isIntraConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R lam]
  exact appxprop7_regime_FOP X y R hR hy hreal hm lam hlam0 hlam

end CriticalFit

/-! ### 2. Signum Connectivity Regime via Minkowski–Weyl & Slices -/

section SignumRegime

private abbrev ConvSpace (ιD : Type*) (P : ℕ) :=
  ((Fin P → ιD → ℝ) × (Fin P → ιD → ℝ)) × ((Fin P → ℝ) × (Fin P → ℝ))

/-- Support-indexed closed polyhedral relaxation `\bar{\mathcal{P}}_{(S₁, S₂)}` for
`AppxProp8:Signum_reg`. -/
@[expose] noncomputable def polyRelaxSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    Set (((Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)) ×
      ((Fin (patternCount X) → ℝ) × (Fin (patternCount X) → ℝ))) :=
  {w | (∑ q : Fin (patternCount X),
      patternDiag X q *ᵥ (X *ᵥ (w.1.1 q - w.1.2 q))) = y ∧
    (∀ q ∈ S₁, w.1.1 q = 0) ∧ (∀ q ∈ S₂, w.1.2 q = 0) ∧
    (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.1 q) r else (X *ᵥ w.1.1 q) r ≤ 0) ∧
    (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.2 q) r else (X *ᵥ w.1.2 q) r ≤ 0) ∧
    (∀ q j, |w.1.1 q j| ≤ w.2.1 q ∧ |w.1.2 q j| ≤ w.2.2 q) ∧
    (∀ q, 0 ≤ w.2.1 q ∧ 0 ≤ w.2.2 q)}

/-- Definitional expansion of `polyRelaxSet`. -/
theorem polyRelaxSet_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    polyRelaxSet X y S₁ S₂ =
      {w | (∑ q : Fin (patternCount X),
          patternDiag X q *ᵥ (X *ᵥ (w.1.1 q - w.1.2 q))) = y ∧
        (∀ q ∈ S₁, w.1.1 q = 0) ∧ (∀ q ∈ S₂, w.1.2 q = 0) ∧
        (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.1 q) r else (X *ᵥ w.1.1 q) r ≤ 0) ∧
        (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.2 q) r else (X *ᵥ w.1.2 q) r ≤ 0) ∧
        (∀ q j, |w.1.1 q j| ≤ w.2.1 q ∧ |w.1.2 q j| ≤ w.2.2 q) ∧
        (∀ q, 0 ≤ w.2.1 q ∧ 0 ≤ w.2.2 q)} := rfl

@[simp, grind =]
theorem mem_polyRelaxSet_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {S₁ S₂ : Finset (Fin (patternCount X))}
    {w : ((Fin (patternCount X) → ιD → ℝ) × (Fin (patternCount X) → ιD → ℝ)) ×
      ((Fin (patternCount X) → ℝ) × (Fin (patternCount X) → ℝ))} :
    w ∈ polyRelaxSet X y S₁ S₂ ↔
      (∑ q : Fin (patternCount X),
        patternDiag X q *ᵥ (X *ᵥ (w.1.1 q - w.1.2 q))) = y ∧
      (∀ q ∈ S₁, w.1.1 q = 0) ∧ (∀ q ∈ S₂, w.1.2 q = 0) ∧
      (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.1 q) r else (X *ᵥ w.1.1 q) r ≤ 0) ∧
      (∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.2 q) r else (X *ᵥ w.1.2 q) r ≤ 0) ∧
      (∀ q j, |w.1.1 q j| ≤ w.2.1 q ∧ |w.1.2 q j| ≤ w.2.2 q) ∧
      (∀ q, 0 ≤ w.2.1 q ∧ 0 ≤ w.2.2 q) := Iff.rfl

private noncomputable def eqDual {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (b : Bool) (r : ιN) :
    Module.Dual ℝ (ConvSpace ιD (patternCount X) × ℝ) where
  toFun w := cond b (1 : ℝ) (-1) *
    ((∑ q, patternDiag X q *ᵥ (X *ᵥ (w.1.1.1 q - w.1.1.2 q))) r - w.2 * y r)
  map_add' w₁ w₂ := by
    have hq (q : Fin (patternCount X)) :
        patternDiag X q *ᵥ (X *ᵥ ((w₁.1.1.1 q + w₂.1.1.1 q) - (w₁.1.1.2 q + w₂.1.1.2 q))) =
          patternDiag X q *ᵥ (X *ᵥ (w₁.1.1.1 q - w₁.1.1.2 q)) +
            patternDiag X q *ᵥ (X *ᵥ (w₂.1.1.1 q - w₂.1.1.2 q)) := by
      rw [show (w₁.1.1.1 q + w₂.1.1.1 q) - (w₁.1.1.2 q + w₂.1.1.2 q) =
          (w₁.1.1.1 q - w₁.1.1.2 q) + (w₂.1.1.1 q - w₂.1.1.2 q) by abel,
        Matrix.mulVec_add, Matrix.mulVec_add]
    simp_rw [Prod.fst_add, Prod.snd_add, Pi.add_apply, hq, Finset.sum_add_distrib]
    simp only [Finset.sum_apply, Pi.add_apply]; ring
  map_smul' c w := by
    have hq (q : Fin (patternCount X)) :
        patternDiag X q *ᵥ (X *ᵥ (c • w.1.1.1 q - c • w.1.1.2 q)) =
          c • (patternDiag X q *ᵥ (X *ᵥ (w.1.1.1 q - w.1.1.2 q))) := by
      rw [← smul_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp_rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hq, ← Finset.smul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def entryDual {ιD : Type*} {P : ℕ} (b s : Bool) (q : Fin P) (j : ιD) :
    Module.Dual ℝ (ConvSpace ιD P × ℝ) where
  toFun w := cond s (1 : ℝ) (-1) * cond b w.1.1.1 w.1.1.2 q j
  map_add' _ _ := by cases b <;> cases s <;> simp [mul_add]
  map_smul' _ _ := by
    cases b <;> cases s <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, cond,
      smul_eq_mul, RingHom.id_apply, mul_left_comm]

private noncomputable def patDual {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (b : Bool) (q : Fin (patternCount X)) (r : ιN) :
    Module.Dual ℝ (ConvSpace ιD (patternCount X) × ℝ) where
  toFun w := (if patternVec X q r then (1 : ℝ) else -1) * (X *ᵥ cond b w.1.1.1 w.1.1.2 q) r
  map_add' _ _ := by cases b <;> simp [Matrix.mulVec_add, mul_add]
  map_smul' _ _ := by cases b <;> simp [Matrix.mulVec_smul, smul_eq_mul, mul_left_comm]

private def boundDual {ιD : Type*} {P : ℕ} (b s : Bool) (q : Fin P) (j : ιD) :
    Module.Dual ℝ (ConvSpace ιD P × ℝ) where
  toFun w := cond b w.1.2.1 w.1.2.2 q - cond s (1 : ℝ) (-1) * cond b w.1.1.1 w.1.1.2 q j
  map_add' _ _ := by
    cases b <;> cases s <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, cond] <;> ring
  map_smul' _ _ := by
    cases b <;> cases s <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, cond,
      smul_eq_mul, RingHom.id_apply] <;> ring

private def nonnegDual {ιD : Type*} {P : ℕ} (b : Bool) (q : Fin P) :
    Module.Dual ℝ (ConvSpace ιD P × ℝ) where
  toFun w := cond b w.1.2.1 w.1.2.2 q
  map_add' _ _ := by cases b <;> simp
  map_smul' _ _ := by cases b <;> simp [smul_eq_mul]

private noncomputable def ineqSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    Set (Module.Dual ℝ (ConvSpace ιD (patternCount X) × ℝ)) :=
  {LinearMap.snd ℝ (ConvSpace ιD (patternCount X)) ℝ} ∪
  (Set.range (fun p : Bool × ιN ↦ eqDual X y p.1 p.2) ∪
  ((fun p : Bool × Fin (patternCount X) × ιD ↦ entryDual true p.1 p.2.1 p.2.2) ''
      (Set.univ ×ˢ ((S₁ : Set _) ×ˢ Set.univ)) ∪
  ((fun p : Bool × Fin (patternCount X) × ιD ↦ entryDual false p.1 p.2.1 p.2.2) ''
      (Set.univ ×ˢ ((S₂ : Set _) ×ˢ Set.univ)) ∪
  (Set.range (fun p : Bool × Fin (patternCount X) × ιN ↦ patDual X p.1 p.2.1 p.2.2) ∪
  (Set.range (fun p : (Bool × Bool) × Fin (patternCount X) × ιD ↦
      boundDual p.1.1 p.1.2 p.2.1 p.2.2) ∪
  Set.range (fun p : Bool × Fin (patternCount X) ↦ nonnegDual p.1 p.2))))))

private lemma ineqSet_finite {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    (ineqSet X y S₁ S₂).Finite := by
  dsimp only [ineqSet]
  refine (Set.finite_singleton _).union ((Set.finite_range _).union
    (((Set.finite_univ.prod (S₁.finite_toSet.prod Set.finite_univ)).image _).union
    (((Set.finite_univ.prod (S₂.finite_toSet.prod Set.finite_univ)).image _).union
    ((Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))))))

private noncomputable def polyCone {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    PointedCone ℝ (ConvSpace ιD (patternCount X) × ℝ) :=
  PointedCone.dual LinearMap.id (ineqSet X y S₁ S₂)

private lemma polyCone_fg {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    (polyCone X y S₁ S₂).FG :=
  PointedCone.DualFG.fg (PointedCone.DualFG.dual_of_finite LinearMap.id
    (ineqSet_finite X y S₁ S₂))

private lemma mem_polyCone_hgt_and_ab {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {S₁ S₂ : Finset (Fin (patternCount X))}
    {w : ConvSpace ιD (patternCount X) × ℝ} (hw : w ∈ polyCone X y S₁ S₂) :
    0 ≤ w.2 ∧ ∀ q, 0 ≤ w.1.2.1 q ∧ 0 ≤ w.1.2.2 q := by
  rw [polyCone, PointedCone.mem_dual] at hw
  refine ⟨hw (Or.inl rfl), fun q ↦ ⟨?_, ?_⟩⟩
  · simpa [nonnegDual] using
      hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(true, q), rfl⟩))))))
  · simpa [nonnegDual] using
      hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(false, q), rfl⟩))))))

private lemma prod_one_mem_polyCone_iff {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {S₁ S₂ : Finset (Fin (patternCount X))}
    {w : ConvSpace ιD (patternCount X)} :
    (w, (1 : ℝ)) ∈ polyCone X y S₁ S₂ ↔ w ∈ polyRelaxSet X y S₁ S₂ := by
  rw [polyCone, PointedCone.mem_dual, mem_polyRelaxSet_iff]
  constructor
  · intro hw
    have hmem {f} (hf : f ∈ ineqSet X y S₁ S₂) : 0 ≤ f (w, (1 : ℝ)) := hw hf
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext r
      have h1 := hmem (Or.inr (Or.inl ⟨(true, r), rfl⟩))
      have h2 := hmem (Or.inr (Or.inl ⟨(false, r), rfl⟩))
      simp only [eqDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at h1 h2; linarith
    · intro q hq; ext j
      have h1 := hmem (Or.inr (Or.inr (Or.inl ⟨(true, q, j), ⟨trivial, hq, trivial⟩, rfl⟩)))
      have h2 := hmem (Or.inr (Or.inr (Or.inl ⟨(false, q, j), ⟨trivial, hq, trivial⟩, rfl⟩)))
      simp only [entryDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at h1 h2
      simp only [Pi.zero_apply]; linarith
    · intro q hq; ext j
      have h1 := hmem (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(true, q, j), ⟨trivial, hq, trivial⟩, rfl⟩))))
      have h2 := hmem (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(false, q, j), ⟨trivial, hq, trivial⟩, rfl⟩))))
      simp only [entryDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at h1 h2
      simp only [Pi.zero_apply]; linarith
    · intro q r
      have h1 := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(true, q, r), rfl⟩)))))
      simp only [patDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at h1
      split_ifs at h1 ⊢ <;> linarith
    · intro q r
      have h1 := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(false, q, r), rfl⟩)))))
      simp only [patDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at h1
      split_ifs at h1 ⊢ <;> linarith
    · intro q j
      have hu1 := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((true, true), q, j), rfl⟩))))))
      have hu2 := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((true, false), q, j), rfl⟩))))))
      have hv1 :=
        hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((false, true), q, j), rfl⟩))))))
      have hv2 :=
        hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨((false, false), q, j), rfl⟩))))))
      simp only [boundDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at hu1 hu2 hv1 hv2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · intro q
      have ha := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(true, q), rfl⟩))))))
      have hb := hmem (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(false, q), rfl⟩))))))
      simp only [nonnegDual, LinearMap.coe_mk, AddHom.coe_mk, cond] at ha hb
      exact ⟨ha, hb⟩
  · rintro ⟨heq, hs1, hs2, hpu, hpv, hbd, hnn⟩ f hf
    change 0 ≤ f (w, (1 : ℝ))
    rcases hf with rfl | ⟨⟨b, r⟩, rfl⟩ | ⟨⟨b, q, j⟩, ⟨_, hq, _⟩, rfl⟩ |
        ⟨⟨b, q, j⟩, ⟨_, hq, _⟩, rfl⟩ | ⟨⟨b, q, r⟩, rfl⟩ | ⟨⟨⟨b, s⟩, q, j⟩, rfl⟩ | ⟨⟨b, q⟩, rfl⟩
    · simp
    · cases b <;> simp only [eqDual, LinearMap.coe_mk, AddHom.coe_mk, cond] <;>
        rw [heq] <;> norm_num
    · cases b <;> simp [entryDual, hs1 q hq]
    · cases b <;> simp [entryDual, hs2 q hq]
    · cases b <;> [have h := hpv q r; have h := hpu q r] <;>
        simp only [patDual, LinearMap.coe_mk, AddHom.coe_mk, cond] <;> split_ifs at h ⊢ <;> linarith
    · cases b <;> cases s <;> simp only [boundDual, LinearMap.coe_mk, AddHom.coe_mk, cond] <;>
        [have h := abs_le.mp (hbd q j).2; have h := abs_le.mp (hbd q j).2;
          have h := abs_le.mp (hbd q j).1; have h := abs_le.mp (hbd q j).1] <;> linarith
    · cases b <;> simp only [nonnegDual, LinearMap.coe_mk, AddHom.coe_mk, cond]
      exacts [(hnn q).2, (hnn q).1]

private noncomputable def polyBound {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) : ℝ :=
  ∑ g ∈ (Classical.choose (polyCone_fg X y S₁ S₂)).positiveSliceGenerators,
    ∑ q : Fin (patternCount X), (|g.2.1 q| + |g.2.2 q|)

/-- Uniform Minkowski–Weyl bound `M > 0` depending only on `(X, y)`. -/
noncomputable def signumPolyBound {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) : ℝ :=
  1 + ∑ S₁ : Finset (Fin (patternCount X)), ∑ S₂ : Finset (Fin (patternCount X)),
    polyBound X y S₁ S₂

private lemma polyBound_nonneg {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    0 ≤ polyBound X y S₁ S₂ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma signumPolyBound_pos {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) : 0 < signumPolyBound X y := by
  have h0 : 0 ≤ ∑ S₁ : Finset (Fin (patternCount X)),
      ∑ S₂ : Finset (Fin (patternCount X)), polyBound X y S₁ S₂ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ polyBound_nonneg X y _ _
  linarith [show signumPolyBound X y = 1 + _ from rfl]

private lemma polyBound_le_signumPolyBound {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    (S₁ S₂ : Finset (Fin (patternCount X))) : polyBound X y S₁ S₂ ≤ signumPolyBound X y := by
  have h1 := Finset.single_le_sum (fun T₂ _ ↦ polyBound_nonneg X y S₁ T₂) (Finset.mem_univ S₂)
  have h2 := Finset.single_le_sum
    (f := fun T₁ ↦ ∑ T₂ : Finset (Fin (patternCount X)), polyBound X y T₁ T₂)
    (fun T₁ _ ↦ Finset.sum_nonneg fun T₂ _ ↦ polyBound_nonneg X y T₁ T₂) (Finset.mem_univ S₁)
  linarith [h1, h2, show signumPolyBound X y = 1 + _ from rfl]

private lemma isClosed_polyRelaxSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X))) :
    IsClosed (polyRelaxSet X y S₁ S₂) := by
  have hceq := isClosed_eq (g := fun _ : ConvSpace ιD (patternCount X) ↦ y)
    (f := fun w ↦ ∑ q, patternDiag X q *ᵥ (X *ᵥ (w.1.1 q - w.1.2 q)))
    (by fun_prop) continuous_const
  have hcs1 := isClosed_iInter fun q ↦ isClosed_iInter fun (_ : q ∈ S₁) ↦
    isClosed_eq (g := fun _ : ConvSpace ιD (patternCount X) ↦ (0 : ιD → ℝ))
      (f := fun w ↦ w.1.1 q) (by fun_prop) continuous_const
  have hcs2 := isClosed_iInter fun q ↦ isClosed_iInter fun (_ : q ∈ S₂) ↦
    isClosed_eq (g := fun _ : ConvSpace ιD (patternCount X) ↦ (0 : ιD → ℝ))
      (f := fun w ↦ w.1.2 q) (by fun_prop) continuous_const
  have hcpu : IsClosed {w : ConvSpace ιD (patternCount X) |
      ∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.1 q) r else (X *ᵥ w.1.1 q) r ≤ 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun q ↦ isClosed_iInter fun r ↦ ?_
    by_cases hp : patternVec X q r = true
    · simp only [hp, ite_true]; exact isClosed_le continuous_const (by fun_prop)
    · simp only [hp]; exact isClosed_le (by fun_prop) continuous_const
  have hcpv : IsClosed {w : ConvSpace ιD (patternCount X) |
      ∀ q r, if patternVec X q r then 0 ≤ (X *ᵥ w.1.2 q) r else (X *ᵥ w.1.2 q) r ≤ 0} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun q ↦ isClosed_iInter fun r ↦ ?_
    by_cases hp : patternVec X q r = true
    · simp only [hp, ite_true]; exact isClosed_le continuous_const (by fun_prop)
    · simp only [hp]; exact isClosed_le (by fun_prop) continuous_const
  have hcbd := isClosed_iInter fun q ↦ isClosed_iInter fun j ↦
    (isClosed_le (f := fun w : ConvSpace ιD (patternCount X) ↦ |w.1.1 q j|)
      (g := fun w ↦ w.2.1 q) (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun w : ConvSpace ιD (patternCount X) ↦ |w.1.2 q j|)
      (g := fun w ↦ w.2.2 q) (by fun_prop) (by fun_prop))
  have hcnn := isClosed_iInter fun q ↦
    (isClosed_le (f := fun _ : ConvSpace ιD (patternCount X) ↦ (0 : ℝ))
      (g := fun w ↦ w.2.1 q) continuous_const (by fun_prop)).inter
    (isClosed_le (f := fun _ : ConvSpace ιD (patternCount X) ↦ (0 : ℝ))
      (g := fun w ↦ w.2.2 q) continuous_const (by fun_prop))
  simpa only [polyRelaxSet_def, Set.ofPred_and, Set.ofPred_forall] using
    hceq.inter (hcs1.inter (hcs2.inter (hcpu.inter (hcpv.inter (hcbd.inter hcnn)))))

private lemma exists_bounded_polyRelaxSet {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (S₁ S₂ : Finset (Fin (patternCount X)))
    {w₀ : ConvSpace ιD (patternCount X)} (hw₀ : w₀ ∈ polyRelaxSet X y S₁ S₂) :
    ∃ w' ∈ polyRelaxSet X y S₁ S₂,
      (∀ q, w'.2.1 q ≤ w₀.2.1 q ∧ w'.2.2 q ≤ w₀.2.2 q) ∧
      (∀ q, w'.2.1 q ≤ signumPolyBound X y ∧ w'.2.2 q ≤ signumPolyBound X y) := by
  let K : Set (ConvSpace ιD (patternCount X)) :=
    {w ∈ polyRelaxSet X y S₁ S₂ | ∀ q, w.2.1 q ≤ w₀.2.1 q ∧ w.2.2 q ≤ w₀.2.2 q}
  have hw₀K : w₀ ∈ K := ⟨hw₀, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hK_closed : IsClosed K := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_polyRelaxSet X y S₁ S₂).inter (isClosed_iInter fun q ↦
      (isClosed_le (f := fun w : ConvSpace ιD (patternCount X) ↦ w.2.1 q)
        (g := fun _ ↦ w₀.2.1 q) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun w : ConvSpace ιD (patternCount X) ↦ w.2.2 q)
        (g := fun _ ↦ w₀.2.2 q) (by fun_prop) continuous_const))
  let B : ℝ := ∑ q : Fin (patternCount X), (w₀.2.1 q + w₀.2.2 q)
  have hle_B {q} : w₀.2.1 q ≤ B ∧ w₀.2.2 q ≤ B := by
    have hq := Finset.single_le_sum (fun r _ ↦
      add_nonneg ((mem_polyRelaxSet_iff.mp hw₀).2.2.2.2.2.2 r).1
        ((mem_polyRelaxSet_iff.mp hw₀).2.2.2.2.2.2 r).2) (Finset.mem_univ q)
    have hnn := (mem_polyRelaxSet_iff.mp hw₀).2.2.2.2.2.2 q
    exact ⟨by linarith, by linarith⟩
  let box : Set (ConvSpace ιD (patternCount X)) :=
    ((Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-B) B) ×ˢ
      (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-B) B)) ×ˢ
    ((Set.univ.pi fun _ ↦ Set.Icc 0 B) ×ˢ (Set.univ.pi fun _ ↦ Set.Icc 0 B))
  have hbox_cpt : IsCompact box :=
    ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hK_sub : K ⊆ box := fun w ⟨hw, hwb⟩ ↦ by
    have hwp := (mem_polyRelaxSet_iff).mp hw
    exact ⟨⟨fun q _ j _ ↦ abs_le.mp ((hwp.2.2.2.2.2.1 q j).1.trans ((hwb q).1.trans hle_B.1)),
        fun q _ j _ ↦ abs_le.mp ((hwp.2.2.2.2.2.1 q j).2.trans ((hwb q).2.trans hle_B.2))⟩,
      ⟨fun q _ ↦ ⟨(hwp.2.2.2.2.2.2 q).1, (hwb q).1.trans hle_B.1⟩,
        fun q _ ↦ ⟨(hwp.2.2.2.2.2.2 q).2, (hwb q).2.trans hle_B.2⟩⟩⟩
  let φ : ConvSpace ιD (patternCount X) → ℝ := fun w ↦ ∑ q, (w.2.1 q + w.2.2 q)
  obtain ⟨w', hw'K, hw'min⟩ := (hbox_cpt.of_isClosed_subset hK_closed hK_sub).exists_isMinOn
    (f := φ) ⟨w₀, hw₀K⟩ (by fun_prop)
  let s := Classical.choose (polyCone_fg X y S₁ S₂)
  have hs_hull : PointedCone.hull ℝ (s : Set _) = polyCone X y S₁ S₂ :=
    Classical.choose_spec (polyCone_fg X y S₁ S₂)
  have hw'cone : (w', (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set _) := by
    rw [hs_hull]; exact prod_one_mem_polyCone_iff.mpr hw'K.1
  have hgen_nn : ∀ z ∈ s, 0 ≤ z.2 := fun z hz ↦
    (mem_polyCone_hgt_and_ab (by rw [← hs_hull]; exact PointedCone.subset_hull hz)).1
  change w' ∈ {x | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set _)} at hw'cone
  rw [Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hgen_nn] at hw'cone
  rcases hw'cone with ⟨q, hq, r, hr, hqr⟩
  have hq_poly : q ∈ polyRelaxSet X y S₁ S₂ := prod_one_mem_polyCone_iff.mp
    (by rw [← hs_hull]; exact Finset.convexHull_positiveSliceGenerators_subset _ hq)
  have hr_nn : ∀ k, 0 ≤ r.2.1 k ∧ 0 ≤ r.2.2 k := (mem_polyCone_hgt_and_ab
    (by rw [← hs_hull]; exact Finset.hull_zeroSliceGenerators_le_comap _ hr)).2
  have hqK : q ∈ K := ⟨hq_poly, fun k ↦ ⟨by
    have h1 : q.2.1 k + r.2.1 k = w'.2.1 k := congrFun (congrArg (fun z ↦ z.2.1) hqr) k
    linarith [(hr_nn k).1, (hw'K.2 k).1], by
    have h2 : q.2.2 k + r.2.2 k = w'.2.2 k := congrFun (congrArg (fun z ↦ z.2.2) hqr) k
    linarith [(hr_nn k).2, (hw'K.2 k).2]⟩⟩
  have hsum_le : φ w' ≤ φ q := hw'min hqK
  have hr_zero : ∀ k, r.2.1 k + r.2.2 k = 0 := by
    have hsum_eq : φ w' = φ q + ∑ k, (r.2.1 k + r.2.2 k) := by
      simp only [φ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : q.2.1 k + r.2.1 k = w'.2.1 k := congrFun (congrArg (fun z ↦ z.2.1) hqr) k
      have h2 : q.2.2 k + r.2.2 k = w'.2.2 k := congrFun (congrArg (fun z ↦ z.2.2) hqr) k
      linarith
    have hnn_sum : 0 ≤ ∑ k, (r.2.1 k + r.2.2 k) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (hr_nn k).1 (hr_nn k).2
    exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      add_nonneg (hr_nn i).1 (hr_nn i).2).mp (by linarith) k (Finset.mem_univ k)
  have hconv : Convex ℝ {x : ConvSpace ιD (patternCount X) |
      ∀ k, x.2.1 k ≤ polyBound X y S₁ S₂ ∧ x.2.2 k ≤ polyBound X y S₁ S₂} := by
    intro x hx y' hy' a b ha hb hab k
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy' ⊢
    exact ⟨(add_le_add (mul_le_mul_of_nonneg_left (hx k).1 ha)
        (mul_le_mul_of_nonneg_left (hy' k).1 hb)).trans_eq (by rw [← add_mul, hab, one_mul]),
      (add_le_add (mul_le_mul_of_nonneg_left (hx k).2 ha)
        (mul_le_mul_of_nonneg_left (hy' k).2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩
  have hq_bd : ∀ k, q.2.1 k ≤ polyBound X y S₁ S₂ ∧ q.2.2 k ≤ polyBound X y S₁ S₂ := by
    refine convexHull_min ?_ hconv hq
    intro g hg k
    have hgk := Finset.single_le_sum (f := fun k' ↦ |g.2.1 k'| + |g.2.2 k'|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    have hgtot : (∑ k', (|g.2.1 k'| + |g.2.2 k'|)) ≤ polyBound X y S₁ S₂ :=
      Finset.single_le_sum (f := fun g' ↦ ∑ k' : Fin (patternCount X), (|g'.2.1 k'| + |g'.2.2 k'|))
        (fun g' _ ↦ Finset.sum_nonneg fun _ _ ↦
          add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_coe.mp hg)
    exact ⟨(le_abs_self _).trans (by linarith [abs_nonneg (g.2.2 k)]),
      (le_abs_self _).trans (by linarith [abs_nonneg (g.2.1 k)])⟩
  refine ⟨w', hw'K.1, hw'K.2, fun k ↦ ?_⟩
  have h1 : q.2.1 k + r.2.1 k = w'.2.1 k := congrFun (congrArg (fun z ↦ z.2.1) hqr) k
  have h2 : q.2.2 k + r.2.2 k = w'.2.2 k := congrFun (congrArg (fun z ↦ z.2.2) hqr) k
  have hM := polyBound_le_signumPolyBound X y S₁ S₂
  exact ⟨by linarith [(hr_nn k).1, (hr_nn k).2, hr_zero k, (hq_bd k).1],
    by linarith [(hr_nn k).1, (hr_nn k).2, hr_zero k, (hq_bd k).2]⟩

private lemma actPattern_convex_comb {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (p : Fin (patternCount X)) {u u' : ιD → ℝ}
    (hu : u ≠ 0 → actPattern X u = patternVec X p) (hzero : u = 0 → u' = 0)
    (hrel : ∀ r, if patternVec X p r then 0 ≤ (X *ᵥ u') r else (X *ᵥ u') r ≤ 0)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hne : (1 - θ) • u + θ • u' ≠ 0) :
    actPattern X ((1 - θ) • u + θ • u') = patternVec X p := by
  have hu0 : u ≠ 0 := fun h0 ↦ hne (by rw [h0, hzero h0, smul_zero, smul_zero, add_zero])
  have hp := hu hu0
  ext r
  have hmul : (X *ᵥ ((1 - θ) • u + θ • u')) r = (1 - θ) * (X *ᵥ u) r + θ * (X *ᵥ u') r := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
  have h1mt : 0 < 1 - θ := sub_pos.mpr hθ1
  cases hpr : patternVec X p r
  · rw [actPattern_eq_false_iff, hmul]
    have ha : (X *ᵥ u) r < 0 := (actPattern_eq_false_iff X u r).mp ((congrFun hp r).trans hpr)
    have hb : (X *ᵥ u') r ≤ 0 := by simpa [hpr] using hrel r
    nlinarith
  · rw [actPattern_def, hmul]
    have ha : 0 ≤ (X *ᵥ u) r := (actPattern_def X u r).mp ((congrFun hp r).trans hpr)
    have hb : 0 ≤ (X *ᵥ u') r := by simpa [hpr] using hrel r
    nlinarith

private lemma exists_convex_step {n : ℕ} {a M lam2 : ℝ} (hlam2 : 0 < lam2) (ha : a ≤ M)
    (hM : 0 < M) (hgt : lam2 * M + 1 < (n : ℝ)) :
    1 ≤ n ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      (1 - θ) * ((n : ℝ) / lam2) + θ * a ≤ ((n - 1 : ℕ) : ℝ) / lam2 := by
  have hq1 : 1 ≤ n := by exact_mod_cast (by nlinarith [mul_nonneg hlam2.le hM.le] : (1 : ℝ) < n).le
  let Δ : ℝ := (n : ℝ) / lam2 - a
  have hΔ : 1 / lam2 < Δ := by
    have h1 : lam2 * a + 1 < (n : ℝ) := by nlinarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ hlam2]
    calc (1 / lam2 + a) * lam2 = 1 + lam2 * a := by field_simp [hlam2.ne']
      _ < (n : ℝ) := by linarith
  have hΔpos : 0 < Δ := lt_trans (one_div_pos.mpr hlam2) hΔ
  let θ : ℝ := ((1 / lam2) / Δ + 1) / 2
  have hfrac1 : (1 / lam2) / Δ < 1 := (div_lt_one hΔpos).mpr hΔ
  have hfrac0 : 0 < (1 / lam2) / Δ := div_pos (one_div_pos.mpr hlam2) hΔpos
  have hθΔ : 1 / lam2 ≤ θ * Δ := ((div_lt_iff₀ hΔpos).mp (by dsimp only [θ]; linarith)).le
  refine ⟨hq1, θ, by dsimp only [θ]; linarith, by dsimp only [θ]; linarith, ?_⟩
  rw [Nat.cast_sub hq1, Nat.cast_one]
  have heq1 : (1 - θ) * ((n : ℝ) / lam2) + θ * a = (n : ℝ) / lam2 - θ * Δ := by
    dsimp only [Δ]; ring
  have heq2 : ((n : ℝ) - 1) / lam2 = (n : ℝ) / lam2 - 1 / lam2 := by ring
  linarith

private lemma minimalConvexifiedParams_bound {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {ts : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ)}
    (hts : ts ∈ minimalConvexifiedParams X y lam) (q : Fin (patternCount X)) :
    (ts.1 q : ℝ) ≤ lam ^ 2 * signumPolyBound X y + 1 ∧
      (ts.2 q : ℝ) ≤ lam ^ 2 * signumPolyBound X y + 1 := by
  classical
  have hts_min := (mem_minimalConvexifiedParams_iff).mp hts
  obtain ⟨uv, huv⟩ := hts_min.prop
  have huv' := (mem_convexifiedSet_iff).mp huv
  let S₁ : Finset (Fin (patternCount X)) := Finset.univ.filter fun p ↦ uv.1 p = 0
  let S₂ : Finset (Fin (patternCount X)) := Finset.univ.filter fun p ↦ uv.2 p = 0
  let w₀ : ConvSpace ιD (patternCount X) :=
    (uv, (fun p ↦ vecInfNorm (uv.1 p), fun p ↦ vecInfNorm (uv.2 p)))
  have hpat_rel {u : ιD → ℝ} {p} (h : u ≠ 0 → actPattern X u = patternVec X p) :
      ∀ r, if patternVec X p r then 0 ≤ (X *ᵥ u) r else (X *ᵥ u) r ≤ 0 := fun r ↦ by
    by_cases h0 : u = 0
    · simp [h0, Matrix.mulVec_zero]
    · split_ifs with hpr
      · exact (actPattern_def X u r).mp ((congrFun (h h0) r).trans hpr)
      · exact ((actPattern_eq_false_iff X u r).mp
          ((congrFun (h h0) r).trans (Bool.eq_false_iff.mpr hpr))).le
  have hw₀_poly : w₀ ∈ polyRelaxSet X y S₁ S₂ := (mem_polyRelaxSet_iff).mpr ⟨huv'.1,
    fun _ hp ↦ (Finset.mem_filter.mp hp).2, fun _ hp ↦ (Finset.mem_filter.mp hp).2,
    fun p ↦ hpat_rel (huv'.2.2.1 p), fun p ↦ hpat_rel (huv'.2.2.2 p),
    fun p j ↦ ⟨abs_apply_le_vecInfNorm (uv.1 p) j, abs_apply_le_vecInfNorm (uv.2 p) j⟩,
    fun p ↦ ⟨vecInfNorm_nonneg _, vecInfNorm_nonneg _⟩⟩
  obtain ⟨w', hw'_poly, hw'le, hw'M⟩ := exists_bounded_polyRelaxSet X y S₁ S₂ hw₀_poly
  have hw'p := (mem_polyRelaxSet_iff).mp hw'_poly
  have perturb_mem (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
      (ts' : (Fin (patternCount X) → ℕ) × (Fin (patternCount X) → ℕ))
      (hbd : ∀ p, (1 - θ) * ((ts.1 p : ℝ) / lam ^ 2) + θ * w'.2.1 p ≤ (ts'.1 p : ℝ) / lam ^ 2 ∧
        (1 - θ) * ((ts.2 p : ℝ) / lam ^ 2) + θ * w'.2.2 p ≤ (ts'.2 p : ℝ) / lam ^ 2) :
      ts' ∈ convexifiedNonemptySet X y lam := by
    refine (mem_convexifiedNonemptySet_iff).mpr
      ⟨(fun p ↦ (1 - θ) • uv.1 p + θ • w'.1.1 p, fun p ↦ (1 - θ) • uv.2 p + θ • w'.1.2 p),
        (mem_convexifiedSet_iff).mpr ⟨?_, fun p ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · have hterm (p : Fin (patternCount X)) :
          patternDiag X p *ᵥ (X *ᵥ (((1 - θ) • uv.1 p + θ • w'.1.1 p) -
            ((1 - θ) • uv.2 p + θ • w'.1.2 p))) =
            (1 - θ) • (patternDiag X p *ᵥ (X *ᵥ (uv.1 p - uv.2 p))) +
              θ • (patternDiag X p *ᵥ (X *ᵥ (w'.1.1 p - w'.1.2 p))) := by
        rw [show ((1 - θ) • uv.1 p + θ • w'.1.1 p) - ((1 - θ) • uv.2 p + θ • w'.1.2 p) =
            (1 - θ) • (uv.1 p - uv.2 p) + θ • (w'.1.1 p - w'.1.2 p) by module,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, huv'.1, hw'p.1, ← add_smul]; simp
    · have hn1 := vecInfNorm_add_le ((1 - θ) • uv.1 p) (θ • w'.1.1 p)
      rw [vecInfNorm_smul, vecInfNorm_smul, abs_of_nonneg (sub_nonneg.mpr hθ1.le),
        abs_of_nonneg hθ0.le] at hn1
      have hw'n : vecInfNorm (w'.1.1 p) ≤ w'.2.1 p :=
        (vecInfNorm_le_iff (hw'p.2.2.2.2.2.2 p).1).mpr fun j ↦ (hw'p.2.2.2.2.2.1 p j).1
      exact (by nlinarith [(huv'.2.1 p).1, hw'n] :
        vecInfNorm ((1 - θ) • uv.1 p + θ • w'.1.1 p) ≤
          (1 - θ) * ((ts.1 p : ℝ) / lam ^ 2) + θ * w'.2.1 p).trans (hbd p).1
    · have hn1 := vecInfNorm_add_le ((1 - θ) • uv.2 p) (θ • w'.1.2 p)
      rw [vecInfNorm_smul, vecInfNorm_smul, abs_of_nonneg (sub_nonneg.mpr hθ1.le),
        abs_of_nonneg hθ0.le] at hn1
      have hw'n : vecInfNorm (w'.1.2 p) ≤ w'.2.2 p :=
        (vecInfNorm_le_iff (hw'p.2.2.2.2.2.2 p).2).mpr fun j ↦ (hw'p.2.2.2.2.2.1 p j).2
      exact (by nlinarith [(huv'.2.1 p).2, hw'n] :
        vecInfNorm ((1 - θ) • uv.2 p + θ • w'.1.2 p) ≤
          (1 - θ) * ((ts.2 p : ℝ) / lam ^ 2) + θ * w'.2.2 p).trans (hbd p).2
    · exact fun p ↦ actPattern_convex_comb X p (huv'.2.2.1 p)
        (fun h0 ↦ hw'p.2.1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
        (hw'p.2.2.2.1 p) hθ0 hθ1
    · exact fun p ↦ actPattern_convex_comb X p (huv'.2.2.2 p)
        (fun h0 ↦ hw'p.2.2.1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
        (hw'p.2.2.2.2.1 p) hθ0 hθ1
  have hlam2 := sq_pos_of_pos hlam; have hM := signumPolyBound_pos X y
  constructor
  · by_contra! hgt
    obtain ⟨hq1, θ, hθ0, hθ1, hstep⟩ := exists_convex_step hlam2 (hw'M q).1 hM hgt
    let ts' := (Function.update ts.1 q (ts.1 q - 1), ts.2)
    have hmem := perturb_mem θ hθ0 hθ1 ts' fun p ↦ ⟨by
      by_cases hp : p = q
      · subst hp; simp only [ts', Function.update_self]; exact hstep
      · simp only [ts', Function.update_of_ne hp]; nlinarith [(hw'le p).1.trans (huv'.2.1 p).1],
      by nlinarith [(hw'le p).2.trans (huv'.2.1 p).2]⟩
    have hbad := (hts_min.2 hmem ⟨fun p ↦ by
      by_cases hp : p = q <;> simp [ts', hp], le_rfl⟩).1 q
    simp only [ts', Function.update_self] at hbad; omega
  · by_contra! hgt
    obtain ⟨hq1, θ, hθ0, hθ1, hstep⟩ := exists_convex_step hlam2 (hw'M q).2 hM hgt
    let ts' := (ts.1, Function.update ts.2 q (ts.2 q - 1))
    have hmem := perturb_mem θ hθ0 hθ1 ts' fun p ↦ ⟨by
      nlinarith [(hw'le p).1.trans (huv'.2.1 p).1], by
      by_cases hp : p = q
      · subst hp; simp only [ts', Function.update_self]; exact hstep
      · simp only [ts', Function.update_of_ne hp]; nlinarith [(hw'le p).2.trans (huv'.2.1 p).2]⟩
    have hbad := (hts_min.2 hmem ⟨le_rfl, fun p ↦ by
      by_cases hp : p = q <;> simp [ts', hp]⟩).2 q
    simp only [ts', Function.update_self] at hbad; omega

/-- Critical regularization `λ_c*(m)` for Signum/AdamW connectivity, strictly positive whenever
`4 * patternCount X + 1 ≤ m`. -/
@[expose] noncomputable def critSignumReg {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) : ℝ :=
  if 4 * patternCount X + 1 ≤ m then
    Real.sqrt (((m : ℝ) / (4 * patternCount X : ℝ) - 1) / signumPolyBound X y)
  else 0

/-- Definitional expansion of `critSignumReg`. -/
theorem critSignumReg_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (m : ℕ) :
    critSignumReg X y m = if 4 * patternCount X + 1 ≤ m then
      Real.sqrt (((m : ℝ) / (4 * patternCount X : ℝ) - 1) / signumPolyBound X y)
    else 0 := rfl

theorem critSignumReg_pos {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (hm : 4 * patternCount X + 1 ≤ m) :
    0 < critSignumReg X y m := by
  rw [critSignumReg_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Real.sqrt_pos]
  have hP : (0 : ℝ) < 4 * patternCount X := by
    exact_mod_cast Nat.mul_pos (by decide) (patternCount_pos X)
  have hm' : (4 * patternCount X : ℝ) < m := by
    exact_mod_cast (by omega : 4 * patternCount X < m)
  exact div_pos (sub_pos.mpr ((one_lt_div hP).mpr hm')) (signumPolyBound_pos X y)

/-- For `4 * patternCount X + 1 ≤ m` and `0 < lam ≤ critSignumReg X y m`,
`critSignumReg X y m > 0`, `signumCritWidth X y lam ≤ m`, and `twoLayerRegSolSet X y maxRegNorm lam`
is preconnected. -/
theorem appxprop8_signum_reg {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ} (hm : 4 * patternCount X + 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ critSignumReg X y m) :
    0 < critSignumReg X y m ∧ signumCritWidth X y lam ≤ m ∧
      IsPreconnected (twoLayerRegSolSet X y (maxRegNorm (m := m)) lam) := by
  have hcrit_pos := critSignumReg_pos X y hm
  have hP : (0 : ℝ) < 4 * patternCount X := by
    exact_mod_cast Nat.mul_pos (by decide) (patternCount_pos X)
  have hM := signumPolyBound_pos X y
  have hrad : 0 ≤ ((m : ℝ) / (4 * patternCount X : ℝ) - 1) / signumPolyBound X y := by
    have hm' : (4 * patternCount X : ℝ) < m := by exact_mod_cast (by omega : 4 * patternCount X < m)
    exact div_nonneg (sub_nonneg.mpr ((one_lt_div hP).mpr hm').le) hM.le
  have hsq : lam ^ 2 ≤ ((m : ℝ) / (4 * patternCount X : ℝ) - 1) / signumPolyBound X y := by
    have hc : critSignumReg X y m ^ 2 =
        ((m : ℝ) / (4 * patternCount X : ℝ) - 1) / signumPolyBound X y := by
      rw [critSignumReg_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Real.sq_sqrt hrad]
    exact (pow_le_pow_left₀ hlam0.le hlam 2).trans_eq hc
  have hm_bound : 4 * (patternCount X : ℝ) +
      4 * lam ^ 2 * signumPolyBound X y * (patternCount X : ℝ) ≤ m := by
    have h1 : lam ^ 2 * signumPolyBound X y + 1 ≤ (m : ℝ) / (4 * patternCount X : ℝ) := by
      linarith [(le_div_iff₀ hM).mp hsq]
    have h2 := (le_div_iff₀ hP).mp h1; linarith
  have hwidth : signumCritWidth X y lam ≤ m := by
    rw [signumCritWidth_def]
    have hsup : ((prop5_dickson X y lam).1.toFinset.sup fun ts ↦ ∑ q, (ts.1 q + ts.2 q)) ≤
        m / 2 := by
      refine Finset.sup_le fun ts hts ↦ ?_
      rw [(prop5_dickson X y lam).1.mem_toFinset] at hts
      have hts_sum : ((2 * ∑ q, (ts.1 q + ts.2 q) : ℕ) : ℝ) ≤ m := by
        have hs : (∑ q, ((ts.1 q : ℝ) + (ts.2 q : ℝ))) ≤
            ∑ _q : Fin (patternCount X), (2 * lam ^ 2 * signumPolyBound X y + 2) :=
          Finset.sum_le_sum fun q _ ↦ by
            have hb := minimalConvexifiedParams_bound hlam0 hts q; linarith [hb.1, hb.2]
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sum, Nat.cast_add] at hs ⊢
        linarith
      have h2m : 2 * ∑ q, (ts.1 q + ts.2 q) ≤ m := by exact_mod_cast hts_sum
      omega
    omega
  exact ⟨hcrit_pos, hwidth, isPreconnected_twoLayerRegSolSet_maxRegNorm_of_ge X y lam hlam0 hwidth⟩

/-- Under `y ≠ 0`, `TwoLayerRealizable X y m`, `4 * patternCount X + 1 ≤ m`, and
`0 < lam ≤ min (critFitReg X y m maxRegNorm) (critSignumReg X y m)`,
`twoLayerRegSolSet X y maxRegNorm lam` is nonempty and connected. -/
theorem prop9_nontrivial_l1 {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m) (hm : 4 * patternCount X + 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ min (critFitReg X y m maxRegNorm) (critSignumReg X y m)) :
    IsConnected (twoLayerRegSolSet X y (maxRegNorm (m := m)) lam) :=
  ⟨(appxlem2_regcrit_fit X y (maxRegNorm (m := m)) (Or.inr (Or.inl rfl)) hy hreal lam hlam0).2.2.mpr
    (hlam.trans (min_le_left _ _)),
   (appxprop8_signum_reg X y hm lam hlam0 (hlam.trans (min_le_right _ _))).2.2⟩

/-- Faithfulness-loss version of `prop9_nontrivial_l1` yielding `IsIntraConnected`. -/
theorem prop9_nontrivial_l1_intra {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (L : (ιN → ℝ) → (ιN → ℝ) → ℝ) (hL_nonneg : ∀ a b, 0 ≤ L a b)
    (hL_zero : ∀ a b, L a b = 0 ↔ a = b) (hm : 4 * patternCount X + 1 ≤ m)
    (lam : ℝ) (hlam0 : 0 < lam)
    (hlam : lam ≤ min (critFitReg X y m maxRegNorm) (critSignumReg X y m)) :
    IsIntraConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) (maxRegNorm (m := m)) lam := by
  rw [isIntraConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero maxRegNorm lam]
  exact prop9_nontrivial_l1 X y hy hreal hm lam hlam0 hlam

end SignumRegime

/-! ### 3. Large-Width Inter-Optimizer Connectivity -/

section InterConnectivityMain

/-- Minimum width threshold `m*_R`: `4 * patternCount X + 1` for `maxRegNorm` and
`4 * patternCount X` for `frobRegNorm` / `opRegNorm`. -/
@[expose] noncomputable def regMinWidth {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {m : ℕ} (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) : ℕ := by
  classical
  exact if R = maxRegNorm then 4 * patternCount X + 1 else 4 * patternCount X

/-- Definitional expansion of `regMinWidth`. -/
theorem regMinWidth_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {m : ℕ} (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) :
    regMinWidth X R = by
      classical
      exact if R = maxRegNorm then 4 * patternCount X + 1 else 4 * patternCount X := rfl

/-- Critical regularization threshold `λ*_R(m)` combining fitting and intra-connectivity. -/
@[expose] noncomputable def regCritLam {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) : ℝ := by
  classical
  exact if R = maxRegNorm then
    min (critFitReg X y m R) (critSignumReg X y m)
  else
    critFitReg X y m R

/-- Definitional expansion of `regCritLam`. -/
theorem regCritLam_def {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) :
    regCritLam X y R = by
      classical
      exact if R = maxRegNorm then
        min (critFitReg X y m R) (critSignumReg X y m)
      else
        critFitReg X y m R := rfl

/-- Transition regularization parameter `λ₂*(λ₁)` separating overlap and disjointness of
`twoLayerRegSolSet X y R₁ lam₁` and `twoLayerRegSolSet X y R₂ t`. -/
@[expose] noncomputable def interCritLam {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam₁ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ t = ∅}

/-- Definitional expansion of `interCritLam`. -/
theorem interCritLam_def {ιN ιD : Type*} [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) (lam₁ : ℝ) :
    interCritLam X y R₁ R₂ lam₁ =
      sInf {t : ℝ | 0 < t ∧ twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ t = ∅} :=
  rfl

private lemma frob_op_ne_max_of_four_le {ιD : Type*} [Fintype ιD] {m : ℕ} (hm : 4 ≤ m) :
    (frobRegNorm (ιD := ιD) (m := m)) ≠ maxRegNorm ∧
      (opRegNorm (ιD := ιD) (m := m)) ≠ maxRegNorm := by
  let α₁ : Fin m → ℝ := fun _ ↦ 1
  have h1_inf : vecInfNorm α₁ = 1 := le_antisymm
    ((vecInfNorm_le_iff zero_le_one).mpr fun _ ↦ by simp [α₁])
    (by simpa [α₁] using abs_apply_le_vecInfNorm α₁ ⟨0, by omega⟩)
  have h2_two : 2 ≤ vecTwoNorm α₁ := by
    rw [vecTwoNorm_eq_sqrt_sum]
    have hs : (∑ _ : Fin m, (1 : ℝ) ^ 2) = m := by simp
    rw [hs]; have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt (by linarith)
  have hmax : maxRegNorm ((0 : Matrix ιD (Fin m) ℝ), α₁) = 1 := by
    rw [maxRegNorm_apply, matMaxNorm_zero, h1_inf]; norm_num
  have hfrob : 2 ≤ frobRegNorm ((0 : Matrix ιD (Fin m) ℝ), α₁) := by
    rw [frobRegNorm_apply, matFrobNorm_zero]; exact h2_two.trans (le_max_right _ _)
  have hop : 2 ≤ opRegNorm ((0 : Matrix ιD (Fin m) ℝ), α₁) := by
    rw [opRegNorm_apply, matOpNorm_zero]; exact h2_two.trans (le_max_right _ _)
  exact ⟨fun heq ↦ by linarith [congrFun heq (0, α₁)],
    fun heq ↦ by linarith [congrFun heq (0, α₁)]⟩

private lemma four_mul_patternCount_le_regMinWidth {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) {m : ℕ} (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ) :
    4 * patternCount X ≤ regMinWidth X R := by
  classical
  rw [regMinWidth_def]; split_ifs <;> omega

private lemma regCritLam_pos_and_isConnected {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = maxRegNorm ∨ R = frobRegNorm ∨ R = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m) (hm : regMinWidth X R ≤ m) :
    0 < regCritLam X y R ∧
      ∀ lam, 0 < lam → lam ≤ regCritLam X y R → IsConnected (twoLayerRegSolSet X y R lam) := by
  classical
  have hm4P : 4 * patternCount X ≤ m := (four_mul_patternCount_le_regMinWidth X R).trans hm
  have hm4 : 4 ≤ m := by have := patternCount_pos X; omega
  have hfit_pos : 0 < critFitReg X y m R := (appxlem2_regcrit_fit X y R
    (hR.elim (Or.inr ∘ Or.inl) (Or.imp id Or.inr)) hy hreal 1 one_pos).1
  rcases hR with rfl | hRfo
  · rw [regMinWidth_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hm
    rw [regCritLam_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact ⟨lt_min hfit_pos (critSignumReg_pos X y hm), fun lam h0 hle ↦
      prop9_nontrivial_l1 X y hy hreal hm lam h0 hle⟩
  · have hne : R ≠ maxRegNorm := by
      rcases hRfo with rfl | rfl
      exacts [(frob_op_ne_max_of_four_le hm4).1, (frob_op_ne_max_of_four_le hm4).2]
    rw [regCritLam_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    exact ⟨hfit_pos, fun lam h0 hle ↦ appxprop7_regime_FOP X y R hRfo hy hreal hm4P lam h0 hle⟩

private lemma natCard_connectedComponents_eq_one {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsConnected S) : Nat.card (ConnectedComponents ↥S) = 1 := by
  have : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp hS
  exact Nat.card_unique

private lemma not_isConnected_and_natCard_eq_two {α : Type*} [TopologicalSpace α]
    {A B : Set α} (hA : IsConnected A) (hB : IsConnected B)
    (hAc : IsClosed A) (hBc : IsClosed B) (hdisj : A ∩ B = ∅) :
    ¬ IsConnected (A ∪ B) ∧ Nat.card (ConnectedComponents ↥(A ∪ B)) = 2 := by
  have hd : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hdisj
  refine ⟨fun hconn ↦ ?_, ?_⟩
  · rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hAc.union hBc)).mp
        hconn.isPreconnected A B hAc hBc Set.Subset.rfl hd with h | h
    · rcases hB.nonempty with ⟨x, hx⟩
      exact hd.notMem_of_mem_left (h (Set.mem_union_right A hx)) hx
    · rcases hA.nonempty with ⟨x, hx⟩
      exact hd.notMem_of_mem_right (h (Set.mem_union_left B hx)) hx
  · let U : Bool → Set ↥(A ∪ B) := fun b ↦ Subtype.val ⁻¹' (cond b A B)
    have hcl (b : Bool) : IsClosed (U b) := by
      cases b <;> [exact hBc.preimage continuous_subtype_val;
        exact hAc.preimage continuous_subtype_val]
    have huniv : ⋃ b, U b = Set.univ := by
      ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact hx.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    have hdisjU : Pairwise (Function.onFun Disjoint U) := fun b₁ b₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro x hx1 hx2
      cases b₁ <;> cases b₂
      · exact hne rfl
      · exact Set.disjoint_iff.mp hd ⟨hx2, hx1⟩
      · exact Set.disjoint_iff.mp hd ⟨hx1, hx2⟩
      · exact hne rfl
    have hclopen (b : Bool) : IsClopen (U b) := ⟨hcl b, by
      rw [← isClosed_compl_iff]
      have hcomp : (U b)ᶜ = U (!b) := by
        ext ⟨x, hx⟩; simp only [Set.mem_compl_iff]
        cases b <;> rcases hx with hxA | hxB
        · exact iff_of_true (fun hxB ↦ Set.disjoint_iff.mp hd ⟨hxA, hxB⟩) hxA
        · exact iff_of_false (fun h ↦ h hxB) (fun hxA ↦ Set.disjoint_iff.mp hd ⟨hxA, hxB⟩)
        · exact iff_of_false (fun h ↦ h hxA) (fun hxB ↦ Set.disjoint_iff.mp hd ⟨hxA, hxB⟩)
        · exact iff_of_true (fun hxA ↦ Set.disjoint_iff.mp hd ⟨hxA, hxB⟩) hxB
      rw [hcomp]; exact hcl (!b)⟩
    have hconnU (b : Bool) : IsConnected (U b) := by
      have himg : Subtype.val '' U b = cond b A B := by
        ext x; simp only [U, Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_union]
        cases b <;> refine ⟨fun ⟨_, _, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        · exact ⟨x, Or.inr hx, hx, rfl⟩
        · exact ⟨x, Or.inl hx, hx, rfl⟩
      have hc : IsConnected (cond b A B) := by cases b <;> assumption
      refine ⟨?_, ?_⟩
      · rcases hc.nonempty with ⟨x, hx⟩
        exact ⟨⟨x, by cases b <;> [exact Or.inr hx; exact Or.inl hx]⟩, by simpa [U] using hx⟩
      · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]; exact hc.isPreconnected
    have heq := ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisjU huniv hconnU
    rw [Nat.card_congr heq]; simp

/-- If `twoLayerRegSolSet X y R₁ lam₁` intersects `twoLayerRegSolSet X y R₂ (regCritLam X y R₂)`,
then `twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂` is connected with one
connected component for all `0 < lam₂ ≤ regCritLam X y R₂`. -/
theorem thm_inter_connectivity_overlap {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR₁ : R₁ = maxRegNorm ∨ R₁ = frobRegNorm ∨ R₁ = opRegNorm)
    (hR₂ : R₂ = maxRegNorm ∨ R₂ = frobRegNorm ∨ R₂ = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (hm : max (regMinWidth X R₁) (regMinWidth X R₂) ≤ m)
    (lam₁ : ℝ) (hlam1_pos : 0 < lam₁) (hlam1_le : lam₁ ≤ regCritLam X y R₁)
    (hover : (twoLayerRegSolSet X y R₁ lam₁ ∩
      twoLayerRegSolSet X y R₂ (regCritLam X y R₂)).Nonempty) :
    ∀ lam₂ : ℝ, 0 < lam₂ → lam₂ ≤ regCritLam X y R₂ →
      IsConnected (twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂) ∧
        Nat.card (ConnectedComponents
          ↥(twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂)) = 1 := by
  have h1 := (regCritLam_pos_and_isConnected X y R₁ hR₁ hy hreal
    ((le_max_left _ _).trans hm)).2 lam₁ hlam1_pos hlam1_le
  have h2 := (regCritLam_pos_and_isConnected X y R₂ hR₂ hy hreal ((le_max_right _ _).trans hm)).2
  intro lam₂ hlam2_pos hlam2_le
  have hinter : (twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ lam₂).Nonempty :=
    hover.mono (Set.inter_subset_inter_right _ (twoLayerRegSolSet_antitone X y R₂
      hlam2_pos hlam2_le))
  have hconn := h1.union hinter (h2 lam₂ hlam2_pos hlam2_le)
  exact ⟨hconn, natCard_connectedComponents_eq_one hconn⟩

/-- Faithfulness-loss version of `thm_inter_connectivity_overlap` yielding `IsInterConnected`. -/
theorem thm_inter_connectivity_overlap_loss {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR₁ : R₁ = maxRegNorm ∨ R₁ = frobRegNorm ∨ R₁ = opRegNorm)
    (hR₂ : R₂ = maxRegNorm ∨ R₂ = frobRegNorm ∨ R₂ = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (L : (ιN → ℝ) → (ιN → ℝ) → ℝ) (hL_nonneg : ∀ a b, 0 ≤ L a b)
    (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    (hm : max (regMinWidth X R₁) (regMinWidth X R₂) ≤ m)
    (lam₁ : ℝ) (hlam1_pos : 0 < lam₁) (hlam1_le : lam₁ ≤ regCritLam X y R₁)
    (hover : (twoLayerRegSolSet X y R₁ lam₁ ∩
      twoLayerRegSolSet X y R₂ (regCritLam X y R₂)).Nonempty) :
    ∀ lam₂ : ℝ, 0 < lam₂ → lam₂ ≤ regCritLam X y R₂ →
      IsInterConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R₁ R₂ lam₁ lam₂ := by
  intro lam₂ hlam2_pos hlam2_le
  rw [isInterConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₁ lam₁,
    regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₂ lam₂]
  exact (thm_inter_connectivity_overlap X y R₁ R₂ hR₁ hR₂ hy hreal hm lam₁ hlam1_pos hlam1_le
    hover lam₂ hlam2_pos hlam2_le).1

/-- If `twoLayerRegSolSet X y R₁ lam₁` and `twoLayerRegSolSet X y R₂ (regCritLam X y R₂)` are
disjoint, then `0 < interCritLam X y R₁ R₂ lam₁ < regCritLam X y R₂`, the union has one connected
component for `0 < lam₂ ≤ interCritLam X y R₁ R₂ lam₁`, and is disjoint with two connected
components for `interCritLam X y R₁ R₂ lam₁ < lam₂ ≤ regCritLam X y R₂`. -/
theorem thm_inter_connectivity_disjoint {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] [DecidableEq ιN]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR₁ : R₁ = maxRegNorm ∨ R₁ = frobRegNorm ∨ R₁ = opRegNorm)
    (hR₂ : R₂ = maxRegNorm ∨ R₂ = frobRegNorm ∨ R₂ = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (hm : max (regMinWidth X R₁) (regMinWidth X R₂) ≤ m)
    (lam₁ : ℝ) (hlam1_pos : 0 < lam₁) (hlam1_le : lam₁ ≤ regCritLam X y R₁)
    (hdisj : twoLayerRegSolSet X y R₁ lam₁ ∩
      twoLayerRegSolSet X y R₂ (regCritLam X y R₂) = ∅) :
    0 < interCritLam X y R₁ R₂ lam₁ ∧
      interCritLam X y R₁ R₂ lam₁ < regCritLam X y R₂ ∧
      (∀ lam₂ : ℝ, 0 < lam₂ → lam₂ ≤ interCritLam X y R₁ R₂ lam₁ →
        IsConnected (twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂) ∧
          Nat.card (ConnectedComponents
            ↥(twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂)) = 1) ∧
      (∀ lam₂ : ℝ, interCritLam X y R₁ R₂ lam₁ < lam₂ → lam₂ ≤ regCritLam X y R₂ →
        twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ lam₂ = ∅ ∧
          ¬ IsConnected (twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂) ∧
          Nat.card (ConnectedComponents
            ↥(twoLayerRegSolSet X y R₁ lam₁ ∪ twoLayerRegSolSet X y R₂ lam₂)) = 2) := by
  have h1 := (regCritLam_pos_and_isConnected X y R₁ hR₁ hy hreal
    ((le_max_left _ _).trans hm)).2 lam₁ hlam1_pos hlam1_le
  obtain ⟨h2max_pos, h2⟩ := regCritLam_pos_and_isConnected X y R₂ hR₂ hy hreal
    ((le_max_right _ _).trans hm)
  let T : Set ℝ := {t : ℝ | 0 < t ∧ twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ t = ∅}
  have hT_ne : T.Nonempty := ⟨regCritLam X y R₂, h2max_pos, hdisj⟩
  have hT_bdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hstar_le : interCritLam X y R₁ R₂ lam₁ ≤ regCritLam X y R₂ := by
    rw [interCritLam_def]; exact csInf_le hT_bdd ⟨h2max_pos, hdisj⟩
  have hstar_pos : 0 < interCritLam X y R₁ R₂ lam₁ := by
    rcases h1.nonempty with ⟨A, hA1⟩
    have hR2_pos : 0 < R₂ A := regNorm_pos_of_mem_zeroLossSet
      (hR₂.elim (Or.inr ∘ Or.inl) (Or.imp id Or.inr)) hy
      (twoLayerRegSolSet_subset_zeroLossSet X y R₁ lam₁ hA1)
    have hinv_le : ∀ t ∈ T, 1 / R₂ A ≤ t := fun t ht ↦ by
      by_contra! hlt
      have hlt' : R₂ A < 1 / t := (lt_div_iff₀ ht.1).mpr
        (by rw [mul_comm]; exact (lt_div_iff₀ hR2_pos).mp hlt)
      have hA2 : A ∈ twoLayerRegSolSet X y R₂ t :=
        (mem_twoLayerRegSolSet_iff).mpr ⟨((mem_twoLayerRegSolSet_iff).mp hA1).1, hlt'.le⟩
      exact Set.notMem_empty A (ht.2 ▸ ⟨hA1, hA2⟩)
    rw [interCritLam_def]; exact lt_of_lt_of_le (one_div_pos.mpr hR2_pos) (le_csInf hT_ne hinv_le)
  have hS1_cpt : IsCompact (twoLayerRegSolSet X y R₁ lam₁) :=
    isCompact_twoLayerRegSolSet X y hR₁ lam₁
  have hR2_ord : R₂ = frobRegNorm ∨ R₂ = maxRegNorm ∨ R₂ = opRegNorm :=
    hR₂.elim (Or.inr ∘ Or.inl) (Or.imp id Or.inr)
  have hinter_star : (twoLayerRegSolSet X y R₁ lam₁ ∩
      twoLayerRegSolSet X y R₂ (interCritLam X y R₁ R₂ lam₁)).Nonempty := by
    by_contra! hne
    obtain ⟨A_min, hA1, hAmin⟩ := hS1_cpt.exists_isMinOn h1.nonempty
      (regNorm_continuous hR2_ord).continuousOn
    have hgt : 1 / interCritLam X y R₁ R₂ lam₁ < R₂ A_min := by
      by_contra! hle
      have hA2 : A_min ∈ twoLayerRegSolSet X y R₂ (interCritLam X y R₁ R₂ lam₁) :=
        (mem_twoLayerRegSolSet_iff).mpr ⟨((mem_twoLayerRegSolSet_iff).mp hA1).1, hle⟩
      exact Set.notMem_empty A_min (hne ▸ ⟨hA1, hA2⟩)
    have hRmin_pos : 0 < R₂ A_min := lt_trans (one_div_pos.mpr hstar_pos) hgt
    have hinv_lt : 1 / R₂ A_min < interCritLam X y R₁ R₂ lam₁ := by
      rw [← one_div_one_div (interCritLam X y R₁ R₂ lam₁)]
      exact one_div_lt_one_div_of_lt (one_div_pos.mpr hstar_pos) hgt
    let lam' : ℝ := (1 / R₂ A_min + interCritLam X y R₁ R₂ lam₁) / 2
    have hlam'_pos : 0 < lam' := by
      have : 0 < 1 / R₂ A_min := one_div_pos.mpr hRmin_pos
      dsimp only [lam']; linarith
    have hlam'_disj : twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ lam' = ∅ := by
      ext B; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hB1 hB2
      have hinv : 1 / lam' < R₂ A_min := by
        rw [← one_div_one_div (R₂ A_min)]
        exact one_div_lt_one_div_of_lt (one_div_pos.mpr hRmin_pos) (by dsimp only [lam']; linarith)
      have hminB : R₂ A_min ≤ R₂ B := hAmin hB1
      linarith [hminB, ((mem_twoLayerRegSolSet_iff).mp hB2).2]
    have hle' : interCritLam X y R₁ R₂ lam₁ ≤ lam' := by
      rw [interCritLam_def]; exact csInf_le hT_bdd ⟨hlam'_pos, hlam'_disj⟩
    linarith [show lam' < interCritLam X y R₁ R₂ lam₁ from by dsimp only [lam']; linarith]
  have hstar_lt : interCritLam X y R₁ R₂ lam₁ < regCritLam X y R₂ := by
    refine lt_of_le_of_ne hstar_le fun heq ↦ ?_
    rcases hinter_star with ⟨A, hA1, hA2⟩
    rw [heq] at hA2; exact Set.notMem_empty A (hdisj ▸ ⟨hA1, hA2⟩)
  refine ⟨hstar_pos, hstar_lt, fun lam₂ hlam2_pos hlam2_le ↦ ?_, fun lam₂ hlam2_gt hlam2_le ↦ ?_⟩
  · have hinter : (twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ lam₂).Nonempty :=
      hinter_star.mono (Set.inter_subset_inter_right _ (twoLayerRegSolSet_antitone X y R₂
        hlam2_pos hlam2_le))
    have hconn := h1.union hinter (h2 lam₂ hlam2_pos (hlam2_le.trans hstar_lt.le))
    exact ⟨hconn, natCard_connectedComponents_eq_one hconn⟩
  · have hlam2_pos : 0 < lam₂ := hstar_pos.trans hlam2_gt
    have hdisj₂ : twoLayerRegSolSet X y R₁ lam₁ ∩ twoLayerRegSolSet X y R₂ lam₂ = ∅ := by
      by_contra! hne
      have hle_t : ∀ t ∈ T, lam₂ < t := fun t ht ↦ by
        by_contra! htle
        rcases hne with ⟨B, hB1, hB2⟩
        exact Set.notMem_empty B (ht.2 ▸ ⟨hB1, twoLayerRegSolSet_antitone X y R₂ ht.1 htle hB2⟩)
      have hle_star : lam₂ ≤ interCritLam X y R₁ R₂ lam₁ := by
        rw [interCritLam_def]; exact le_csInf hT_ne fun t ht ↦ (hle_t t ht).le
      linarith
    have hconn2 := h2 lam₂ hlam2_pos hlam2_le
    exact ⟨hdisj₂, not_isConnected_and_natCard_eq_two h1 hconn2 hS1_cpt.isClosed
      (isCompact_twoLayerRegSolSet X y hR₂ lam₂).isClosed hdisj₂⟩

/-- Faithfulness-loss version of `thm_inter_connectivity_disjoint` for `IsInterConnected`. -/
theorem thm_inter_connectivity_disjoint_loss {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    [DecidableEq ιN] (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (R₁ R₂ : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR₁ : R₁ = maxRegNorm ∨ R₁ = frobRegNorm ∨ R₁ = opRegNorm)
    (hR₂ : R₂ = maxRegNorm ∨ R₂ = frobRegNorm ∨ R₂ = opRegNorm)
    (hy : y ≠ 0) (hreal : TwoLayerRealizable X y m)
    (L : (ιN → ℝ) → (ιN → ℝ) → ℝ) (hL_nonneg : ∀ a b, 0 ≤ L a b)
    (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    (hm : max (regMinWidth X R₁) (regMinWidth X R₂) ≤ m)
    (lam₁ : ℝ) (hlam1_pos : 0 < lam₁) (hlam1_le : lam₁ ≤ regCritLam X y R₁)
    (hdisj : twoLayerRegSolSet X y R₁ lam₁ ∩
      twoLayerRegSolSet X y R₂ (regCritLam X y R₂) = ∅) :
    (∀ lam₂ : ℝ, 0 < lam₂ → lam₂ ≤ interCritLam X y R₁ R₂ lam₁ →
      IsInterConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R₁ R₂ lam₁ lam₂) ∧
    (∀ lam₂ : ℝ, interCritLam X y R₁ R₂ lam₁ < lam₂ → lam₂ ≤ regCritLam X y R₂ →
      ¬ IsInterConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R₁ R₂ lam₁ lam₂) := by
  have hmain := thm_inter_connectivity_disjoint X y R₁ R₂ hR₁ hR₂ hy hreal hm lam₁
    hlam1_pos hlam1_le hdisj
  refine ⟨fun lam₂ h0 hle ↦ ?_, fun lam₂ hgt hle ↦ ?_⟩
  · rw [isInterConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₁ lam₁,
      regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₂ lam₂]
    exact (hmain.2.2.1 lam₂ h0 hle).1
  · rw [isInterConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₁ lam₁,
      regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R₂ lam₂]
    exact (hmain.2.2.2 lam₂ hgt hle).2.1

end InterConnectivityMain

end Papers.arxiv_2605_09991
