module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Quantum.PositiveMaps
public import PaperLib.InformationTheory.UnitaryDesign.HaarSecondMoment
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_31969.JointThermalModel

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Instances.Matrix

/-!
# Total-Energy Shells, Generic Thermal Processes, and Reduced Thermal Channel

Formalization of the total-energy spectral shell decomposition, uniform and Haar-random thermal
processes, the infinite-bath reduced thermal quantum channel, and the closed-form stochastic
transition matrix and heat-flow reduction from Joye and Merkli, *The contact temperature of
arbitrary quantum states* (`arXiv:2606.31969v1`), Section 2.4 and Section 4.

## Main declarations

- **Total-energy shells and block unitaries**: `ShellIdx`, `shellIdxEquiv`, `shellDegeneracy`,
  `shellDegeneracy_eq_of_mem_Ico`, `shellDegeneracy_eq_of_le`, `unitaryOfShellUnitaries`, and
  `isThermalProcess_unitaryOfShellUnitaries`.
- **Genericity assumptions `(G)` and `(R)`**: `IsUniformThermalProcess`,
  `uniformThermalProcess_of_equal_shell_probs`, `exists_uniformThermalProcess`,
  `infiniteHaarShellMeasure`, and `integral_infiniteHaarShellMeasure_normSq`.
- **Reduced thermal channel**: `thermometerChannel`,
  `isPositiveMap_thermometerChannel`, `isTracePreservingMap_thermometerChannel`,
  `thermometerChannel_systemGibbs`, and
  `energyFlowA_eq_trace_thermometerChannel`.
- **Stochastic matrix and closed-form heat-flow reductions**: `thermometerStochasticMatrix`,
  `thermometerStochasticMatrix_eq_tsum`, `energyFlowA_eq_stochasticMatrix`,
  `thermometerStochasticMatrix_eq_of_uniform`,
  `energyFlowA_eq_of_uniform`, `integral_infiniteHaarShellMeasure_thermometerStochasticMatrix`,
  and `integral_infiniteHaarShellMeasure_energyFlowA`.

## Source correspondence

- `\label{m3'}`, `\label{ellj}`: `ShellIdx`, `shellDegeneracy`, `shellDegeneracy_eq_of_mem_Ico`,
  `shellDegeneracy_eq_of_le`, `unitaryOfShellUnitaries`, `isThermalProcess_unitaryOfShellUnitaries`.
- `\label{m2}`: `IsUniformThermalProcess`, `uniformThermalProcess_of_equal_shell_probs`,
  `exists_uniformThermalProcess`, `infiniteHaarShellMeasure`,
  `integral_infiniteHaarShellMeasure_normSq`.
- `\label{defPhibeta}`, `\label{invargibbs}`: `thermometerChannel`,
  `isPositiveMap_thermometerChannel`, `isTracePreservingMap_thermometerChannel`,
  `thermometerChannel_systemGibbs`.
- `\label{defGqCh}`, `\label{33}`: `thermometerStochasticMatrix`,
  `energyFlowA_eq_stochasticMatrix`, `thermometerStochasticMatrix_eq_of_uniform`,
  `energyFlowA_eq_of_uniform`, `integral_infiniteHaarShellMeasure_thermometerStochasticMatrix`,
  `integral_infiniteHaarShellMeasure_energyFlowA`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Topology UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace LinearPMap Matrix lp

namespace Papers.arxiv_2606_31969

/-! ### 1. Total-Energy Shells, Degeneracies, and Direct-Sum Block Unitaries -/

/-- Product basis indices `q = (j, k, m)` lying in the integer total-energy shell
`l_j + k = \ell`. -/
@[expose]
def ShellIdx {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) : Type :=
  {q : Fin d × (ℕ × Fin m_B) // l q.1 + q.2.1 = ℓ}

/-- Canonical equivalence identifying `ShellIdx l m_B ℓ` with pairs `((j, hj), m)` satisfying
`l j ≤ ℓ`, via `k = ℓ - l j`. -/
def shellIdxEquiv {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) :
    ShellIdx l m_B ℓ ≃ {j : Fin d // l j ≤ ℓ} × Fin m_B where
  toFun q := (⟨q.1.1, Nat.le.intro q.2⟩, q.1.2.2)
  invFun p := ⟨(p.1.1, (ℓ - l p.1.1, p.2)), Nat.add_sub_of_le p.1.2⟩
  left_inv := fun ⟨⟨j, k, _⟩, hq⟩ ↦ by
    have hk : ℓ - l j = k := by change l j + k = ℓ at hq; omega
    exact Subtype.ext (Prod.ext rfl (Prod.ext hk rfl))
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Prod.ext (Subtype.ext rfl) rfl

instance instDecidableEqShellIdx {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) :
    DecidableEq (ShellIdx l m_B ℓ) :=
  inferInstanceAs (DecidableEq {q : Fin d × (ℕ × Fin m_B) // l q.1 + q.2.1 = ℓ})

instance instFintypeShellIdx {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) :
    Fintype (ShellIdx l m_B ℓ) :=
  Fintype.ofEquiv ({j : Fin d // l j ≤ ℓ} × Fin m_B) (shellIdxEquiv l m_B ℓ).symm

/-- Finite degeneracy `g_\ell = |\mathrm{ShellIdx}\, l\, m_{\mathrm{B}}\, \ell|` of the integer
total-energy shell `\ell`. -/
def shellDegeneracy {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) : ℕ :=
  Fintype.card (ShellIdx l m_B ℓ)

theorem shellDegeneracy_def {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) :
    shellDegeneracy l m_B ℓ = Fintype.card (ShellIdx l m_B ℓ) := by rfl

/-- Factorization of `shellDegeneracy` into the count of accessible system levels `l_j \le \ell`
times the bath degeneracy `m_B`. -/
theorem shellDegeneracy_eq_card_mul {d : ℕ} (l : Fin d → ℕ) (m_B ℓ : ℕ) :
    shellDegeneracy l m_B ℓ = Fintype.card {j : Fin d // l j ≤ ℓ} * m_B := by
  rw [shellDegeneracy_def, Fintype.card_congr (shellIdxEquiv l m_B ℓ), Fintype.card_prod,
    Fintype.card_fin]

/-- Positivity of `shellDegeneracy l m_B ℓ` whenever `d > 0`, `m_B > 0`, and `l 0 = 0`. -/
theorem shellDegeneracy_pos {d : ℕ} [NeZero d] (l : Fin d → ℕ) (hl0 : l 0 = 0)
    (m_B : ℕ) [NeZero m_B] (ℓ : ℕ) : 0 < shellDegeneracy l m_B ℓ := by
  rw [shellDegeneracy_def, Fintype.card_pos_iff]
  exact ⟨⟨(0, (ℓ, 0)), by simp [hl0]⟩⟩

/-- On the ascending shell interval `l_s \le \ell < l_{s+1}`, the shell degeneracy equals
`(s.1 + 1) * m_B`. -/
theorem shellDegeneracy_eq_of_mem_Ico {d : ℕ} {l : Fin d → ℕ} (hl : StrictMono l)
    (m_B : ℕ) {s : Fin d} (hs : s.1 + 1 < d) {ℓ : ℕ}
    (hlo : l s ≤ ℓ) (hhi : ℓ < l ⟨s.1 + 1, hs⟩) :
    shellDegeneracy l m_B ℓ = (s.1 + 1) * m_B := by
  rw [shellDegeneracy_eq_card_mul]
  have heq : {j : Fin d // l j ≤ ℓ} ≃ Fin (s.1 + 1) :=
    { toFun := fun j ↦ ⟨j.1.1, by
        by_contra hge
        have hle : (⟨s.1 + 1, hs⟩ : Fin d) ≤ j.1 := Fin.mk_le_of_le_val (Nat.not_lt.mp hge)
        exact Nat.not_lt.mpr (le_trans (hl.monotone hle) j.2) hhi⟩
      invFun := fun i ↦ ⟨⟨i.1, Nat.lt_trans i.2 hs⟩, by
        have hle : (⟨i.1, Nat.lt_trans i.2 hs⟩ : Fin d) ≤ s :=
          Fin.le_def.mpr (Nat.lt_succ_iff.mp i.2)
        exact le_trans (hl.monotone hle) hlo⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Above the top system threshold `l_{d-1} \le \ell`, the shell degeneracy saturates at
`d * m_B`. -/
theorem shellDegeneracy_eq_of_le {d : ℕ} [NeZero d] {l : Fin d → ℕ} (hl : StrictMono l)
    (m_B : ℕ) {ℓ : ℕ} (hlo : l ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ ≤ ℓ) :
    shellDegeneracy l m_B ℓ = d * m_B := by
  rw [shellDegeneracy_eq_card_mul]
  have heq : {j : Fin d // l j ≤ ℓ} ≃ Fin d :=
    { toFun := Subtype.val
      invFun := fun j ↦ ⟨j, by
        have hle : j ≤ ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ :=
          Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2)
        exact le_trans (hl.monotone hle) hlo⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

section BlockUnitary

private def sigmaShellEquiv {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ) :
    (Σ ℓ : ℕ, ShellIdx l m_B ℓ) ≃ Fin d × (ℕ × Fin m_B) where
  toFun x := x.2.1
  invFun q := ⟨l q.1 + q.2.1, ⟨q, rfl⟩⟩
  left_inv := by rintro ⟨ℓ, ⟨q, rfl⟩⟩; rfl
  right_inv _ := rfl

@[simp]
private lemma sigmaShellEquiv_apply {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ)
    (x : Σ ℓ : ℕ, ShellIdx l m_B ℓ) : sigmaShellEquiv l m_B x = x.2.1 := rfl

private def shellBlockApply {d m_B : ℕ} (l : Fin d → ℕ)
    (M : ∀ ℓ : ℕ, Matrix (ShellIdx l m_B ℓ) (ShellIdx l m_B ℓ) ℂ)
    (f : Fin d × (ℕ × Fin m_B) → ℂ) (q : Fin d × (ℕ × Fin m_B)) : ℂ :=
  ∑ r : ShellIdx l m_B (l q.1 + q.2.1), M (l q.1 + q.2.1) ⟨q, rfl⟩ r * f r.1

private lemma shellBlockApply_eq_of_shell {d m_B : ℕ} (l : Fin d → ℕ)
    (M : ∀ ℓ : ℕ, Matrix (ShellIdx l m_B ℓ) (ShellIdx l m_B ℓ) ℂ)
    (f : Fin d × (ℕ × Fin m_B) → ℂ) {ℓ : ℕ} (p : ShellIdx l m_B ℓ) :
    shellBlockApply l M f p.1 = ∑ r : ShellIdx l m_B ℓ, M ℓ p r * f r.1 := by
  rcases p with ⟨_, rfl⟩; rfl

private lemma sum_shell_norm_sq_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    (∑ p : α, ‖∑ r : α, (U : Matrix α α ℂ) p r * v r‖ ^ 2) = ∑ r : α, ‖v r‖ ^ 2 := by
  apply Complex.ofReal_injective; push_cast
  have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm,
      RCLike.star_def]
  simp_rw [hnorm, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have hunit : ∀ q r : α,
      (∑ p : α, star ((U : Matrix α α ℂ) p q) * (U : Matrix α α ℂ) p r) =
        (1 : Matrix α α ℂ) q r := fun q r ↦ by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply]
      using congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) q) r
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : (∑ r : α, ∑ p : α,
        (star ((U : Matrix α α ℂ) p q) * star (v q)) * ((U : Matrix α α ℂ) p r * v r)) =
      ∑ r : α, star (v q) * (1 : Matrix α α ℂ) q r * v r :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [← hunit q r, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hinner, Finset.sum_eq_single q]
  · simp
  · intro r _ hrq; simp [Ne.symm hrq]
  · exact fun hq ↦ (hq (Finset.mem_univ q)).elim

private lemma hasSum_shellBlockApply_norm_sq {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) (f : JointSpace d m_B) :
    HasSum (fun q : Fin d × (ℕ × Fin m_B) ↦
      ‖shellBlockApply l (fun ℓ ↦ (V ℓ).1) f q‖ ^ 2) (‖f‖ ^ 2) := by
  have hf_sum : HasSum (fun q : Fin d × (ℕ × Fin m_B) ↦ ‖f q‖ ^ 2) (‖f‖ ^ 2) := by
    have hs := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs hnorm
    exact hnorm ▸ hs.hasSum
  have hf_sig : HasSum (fun x : Σ ℓ : ℕ, ShellIdx l m_B ℓ ↦ ‖f (sigmaShellEquiv l m_B x)‖ ^ 2)
      (‖f‖ ^ 2) := (Equiv.hasSum_iff (sigmaShellEquiv l m_B)).mpr hf_sum
  have hℓ_sum : HasSum (fun ℓ : ℕ ↦ ∑ r : ShellIdx l m_B ℓ, ‖f r.1‖ ^ 2) (‖f‖ ^ 2) :=
    hf_sig.sigma fun _ ↦ hasSum_fintype _
  have hfib : ∀ ℓ : ℕ, (∑ p : ShellIdx l m_B ℓ,
        ‖shellBlockApply l (fun ℓ' ↦ (V ℓ').1) f p.1‖ ^ 2) =
      ∑ r : ShellIdx l m_B ℓ, ‖f r.1‖ ^ 2 := fun ℓ ↦ by
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (sum_shell_norm_sq_eq (V ℓ) fun r ↦ f r.1)
    rw [shellBlockApply_eq_of_shell]
  have hblk_sig : HasSum (fun x : Σ ℓ : ℕ, ShellIdx l m_B ℓ ↦
      ‖shellBlockApply l (fun ℓ ↦ (V ℓ).1) f (sigmaShellEquiv l m_B x)‖ ^ 2) (‖f‖ ^ 2) := by
    refine HasSum.sigma_of_hasSum ?_ (fun _ ↦ hasSum_fintype _)
      ((summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩)
    · exact hℓ_sum.congr_fun fun ℓ ↦ hfib ℓ
    · exact hℓ_sum.summable.congr fun ℓ ↦ (hfib ℓ).symm.trans (tsum_fintype _).symm
  exact (Equiv.hasSum_iff (sigmaShellEquiv l m_B)).mp hblk_sig

private lemma memℓp_shellBlockApply {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) (f : JointSpace d m_B) :
    Memℓp (shellBlockApply l (fun ℓ ↦ (V ℓ).1) f) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine (hasSum_shellBlockApply_norm_sq l V f).summable.congr fun q ↦ ?_
  simp only [ENNReal.toReal_ofNat]; exact (Real.rpow_two _).symm

private def lpShellMap {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) (f : JointSpace d m_B) :
    JointSpace d m_B :=
  ⟨shellBlockApply l (fun ℓ ↦ (V ℓ).1) f, memℓp_shellBlockApply l V f⟩

private lemma norm_lpShellMap {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) (f : JointSpace d m_B) :
    ‖lpShellMap l V f‖ = ‖f‖ := by
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (lpShellMap l V f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hsq : ‖lpShellMap l V f‖ ^ 2 = ‖f‖ ^ 2 :=
    hnorm.trans (hasSum_shellBlockApply_norm_sq l V f).tsum_eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma shellBlockApply_comp_inv {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) (f : Fin d × (ℕ × Fin m_B) → ℂ) :
    shellBlockApply l (fun ℓ ↦ (star (V ℓ)).1) (shellBlockApply l (fun ℓ ↦ (V ℓ).1) f) = f := by
  ext q
  let ℓ₀ : ℕ := l q.1 + q.2.1
  let q_sh : ShellIdx l m_B ℓ₀ := ⟨q, rfl⟩
  have hunit : ∀ r : ShellIdx l m_B ℓ₀,
      (∑ p : ShellIdx l m_B ℓ₀, (star (V ℓ₀)).1 q_sh p * (V ℓ₀).1 p r) =
        (1 : Matrix (ShellIdx l m_B ℓ₀) (ShellIdx l m_B ℓ₀) ℂ) q_sh r := fun r ↦ by
    rw [show (star (V ℓ₀)).1 = star (V ℓ₀).1 from rfl]
    simpa only [Matrix.mul_apply] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (V ℓ₀).2) q_sh) r
  change (∑ p : ShellIdx l m_B ℓ₀,
    (star (V ℓ₀)).1 q_sh p * shellBlockApply l (fun ℓ ↦ (V ℓ).1) f p.1) = f q
  have hexp : (∑ p : ShellIdx l m_B ℓ₀,
        (star (V ℓ₀)).1 q_sh p * shellBlockApply l (fun ℓ ↦ (V ℓ).1) f p.1) =
      ∑ r : ShellIdx l m_B ℓ₀,
        (1 : Matrix (ShellIdx l m_B ℓ₀) (ShellIdx l m_B ℓ₀) ℂ) q_sh r * f r.1 := by
    simp_rw [shellBlockApply_eq_of_shell, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hunit r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ (mul_assoc _ _ _).symm
  rw [hexp, Finset.sum_eq_single q_sh]
  · simp [q_sh]
  · intro r _ hr; simp [Ne.symm hr]
  · exact fun hq ↦ (hq (Finset.mem_univ _)).elim

private def lpShellUnitary {d m_B : ℕ} (l : Fin d → ℕ)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) :
    JointSpace d m_B ≃ₗᵢ[ℂ] JointSpace d m_B where
  toFun := lpShellMap l V
  invFun := lpShellMap l fun ℓ ↦ star (V ℓ)
  map_add' f g := by
    ext q
    change (∑ r : ShellIdx l m_B (l q.1 + q.2.1),
        (V (l q.1 + q.2.1)).1 ⟨q, rfl⟩ r * (f r.1 + g r.1)) =
      (∑ r : ShellIdx l m_B (l q.1 + q.2.1), (V (l q.1 + q.2.1)).1 ⟨q, rfl⟩ r * f r.1) +
        ∑ r : ShellIdx l m_B (l q.1 + q.2.1), (V (l q.1 + q.2.1)).1 ⟨q, rfl⟩ r * g r.1
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext q
    change (∑ r : ShellIdx l m_B (l q.1 + q.2.1),
        (V (l q.1 + q.2.1)).1 ⟨q, rfl⟩ r * (c * f r.1)) =
      c * ∑ r : ShellIdx l m_B (l q.1 + q.2.1), (V (l q.1 + q.2.1)).1 ⟨q, rfl⟩ r * f r.1
    simp only [mul_left_comm c, Finset.mul_sum]
  left_inv f := by ext q; exact congrFun (shellBlockApply_comp_inv l V f) q
  right_inv f := by
    ext q
    simpa [lpShellMap, star_star] using
      congrFun (shellBlockApply_comp_inv l (fun ℓ ↦ star (V ℓ)) f) q
  norm_map' := norm_lpShellMap l V

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

/-- Direct-sum unitary `U = \bigoplus_{\ell=0}^\infty V^{(\ell)}` on `H_AB` assembled from a family
of finite-dimensional shell unitaries `V ℓ` on `ShellIdx l m_B ℓ`. -/
def unitaryOfShellUnitaries (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (l : Fin d → ℕ) (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) :
    H_AB ≃ₗᵢ[ℂ] H_AB :=
  ψAB.repr.trans ((lpShellUnitary l V).trans ψAB.repr.symm)

/-- Within a common total-energy shell `\ell`, the matrix elements of `unitaryOfShellUnitaries`
in the basis `ψAB` coincide with the entries of `V ℓ`. -/
@[simp]
theorem inner_unitaryOfShellUnitaries_shell (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (l : Fin d → ℕ) (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ)
    (ℓ : ℕ) (p q : ShellIdx l m_B ℓ) :
    ⟪ψAB p.1, unitaryOfShellUnitaries ψAB l V (ψAB q.1)⟫_ℂ =
      (V ℓ : Matrix (ShellIdx l m_B ℓ) (ShellIdx l m_B ℓ) ℂ) p q := by
  classical
  rw [← ψAB.repr_apply_apply]
  simp only [unitaryOfShellUnitaries, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, ψAB.repr_self]
  change shellBlockApply l (fun ℓ' ↦ (V ℓ').1)
    (lp.single (E := fun _ : Fin d × (ℕ × Fin m_B) ↦ ℂ) 2 q.1 (1 : ℂ)) p.1 = _
  rw [shellBlockApply_eq_of_shell, Finset.sum_eq_single q]
  · simp [lp.single_apply]
  · intro r _ hrq
    have hval : r.1 ≠ q.1 := fun h ↦ hrq (Subtype.ext h)
    simp [lp.single_apply, Pi.single_eq_of_ne hval]
  · exact fun hq ↦ (hq (Finset.mem_univ q)).elim

/-- Matrix elements of `unitaryOfShellUnitaries` vanish between product states lying in distinct
integer total-energy shells. -/
theorem inner_unitaryOfShellUnitaries_of_ne (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (l : Fin d → ℕ) (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ)
    {p q : Fin d × (ℕ × Fin m_B)} (hne : l p.1 + p.2.1 ≠ l q.1 + q.2.1) :
    ⟪ψAB p, unitaryOfShellUnitaries ψAB l V (ψAB q)⟫_ℂ = 0 := by
  classical
  rw [← ψAB.repr_apply_apply]
  simp only [unitaryOfShellUnitaries, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, ψAB.repr_self]
  change (∑ r : ShellIdx l m_B (l p.1 + p.2.1),
    (V (l p.1 + p.2.1)).1 ⟨p, rfl⟩ r *
      (lp.single (E := fun _ : Fin d × (ℕ × Fin m_B) ↦ ℂ) 2 q (1 : ℂ)) r.1) = 0
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hval : r.1 ≠ q := fun h ↦ hne (r.2.symm.trans (by rw [h]))
  simp [lp.single_apply, Pi.single_eq_of_ne hval]

/-- Every block-diagonal shell unitary `unitaryOfShellUnitaries ψAB l V` is a thermal process under
the commensurability relations `\eta_k = k / N` and `\varepsilon_s = \varepsilon_0 + l_s / N`. -/
theorem isThermalProcess_unitaryOfShellUnitaries [NeZero d] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hη : ∀ k : ℕ, η k = (k : ℝ) / N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (V : ∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) :
    IsThermalProcess ε η ψAB (unitaryOfShellUnitaries ψAB l V) := by
  rw [isThermalProcess_iff_shell_inner_eq_zero hN hη hε]
  exact fun _ _ hne ↦ inner_unitaryOfShellUnitaries_of_ne ψAB l V hne

end BlockUnitary

/-! ### 2. Genericity Assumptions (G) and (R): Uniformity, DFT Existence, and Haar Measure -/

section UniformAndHaar

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]

/-- Genericity assumption `(G)`: `U` is a thermal process whose transition probabilities between
all pairs of product eigenstates in each total-energy shell `\ell` equal `1 / g_\ell`. -/
def IsUniformThermalProcess (ε : Fin d → ℝ) (η : ℕ → ℝ) (l : Fin d → ℕ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) : Prop :=
  IsThermalProcess ε η ψAB U ∧
    ∀ (ℓ : ℕ) (p q : ShellIdx l m_B ℓ),
      ‖⟪ψAB p.1, U (ψAB q.1)⟫_ℂ‖ ^ 2 = (shellDegeneracy l m_B ℓ : ℝ)⁻¹

theorem isUniformThermalProcess_def (ε : Fin d → ℝ) (η : ℕ → ℝ) (l : Fin d → ℕ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB) :
    IsUniformThermalProcess ε η l ψAB U =
      (IsThermalProcess ε η ψAB U ∧
        ∀ (ℓ : ℕ) (p q : ShellIdx l m_B ℓ),
          ‖⟪ψAB p.1, U (ψAB q.1)⟫_ℂ‖ ^ 2 = (shellDegeneracy l m_B ℓ : ℝ)⁻¹) := by rfl

theorem IsUniformThermalProcess.isThermalProcess {ε : Fin d → ℝ} {η : ℕ → ℝ} {l : Fin d → ℕ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) : IsThermalProcess ε η ψAB U := by
  exact hU.1

theorem IsUniformThermalProcess.norm_inner_sq_eq {ε : Fin d → ℝ} {η : ℕ → ℝ} {l : Fin d → ℕ}
    {ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB} {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) (ℓ : ℕ) (p q : ShellIdx l m_B ℓ) :
    ‖⟪ψAB p.1, U (ψAB q.1)⟫_ℂ‖ ^ 2 = (shellDegeneracy l m_B ℓ : ℝ)⁻¹ := by
  exact hU.2 ℓ p q

/-- Unitarity pins down the uniform shell transition probability: if `U` is a thermal process
inducing equal transition probabilities within each total-energy shell `\ell`, then that common
probability on shell `\ell` must equal `(shellDegeneracy l m_B ℓ : ℝ)⁻¹`. -/
theorem uniformThermalProcess_of_equal_shell_probs [NeZero d] {ε : Fin d → ℝ} {η : ℕ → ℝ}
    {N : ℕ} (hN : 0 < N) (hη : ∀ k : ℕ, η k = (k : ℝ) / N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U)
    (heq : ∀ ℓ : ℕ, ∃ c : ℝ, ∀ p q : ShellIdx l m_B ℓ, ‖⟪ψAB p.1, U (ψAB q.1)⟫_ℂ‖ ^ 2 = c) :
    IsUniformThermalProcess ε η l ψAB U := by
  refine ⟨hU, fun ℓ p₀ q₀ ↦ ?_⟩
  obtain ⟨c, hc⟩ := heq ℓ
  have hsel := (isThermalProcess_iff_shell_inner_eq_zero hN hη hε ψAB U).mp hU
  have hparseval : HasSum (fun r : Fin d × (ℕ × Fin m_B) ↦ ‖⟪ψAB r, U (ψAB q₀.1)⟫_ℂ‖ ^ 2) 1 := by
    have hs := (lp.memℓp (ψAB.repr (U (ψAB q₀.1)))).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (ψAB.repr (U (ψAB q₀.1)))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
      ψAB.orthonormal.1 q₀.1, one_pow, ψAB.repr_apply_apply] at hs hnorm
    exact hnorm ▸ hs.hasSum
  have hsig := ((Equiv.hasSum_iff (sigmaShellEquiv l m_B)).mpr hparseval).sigma
    fun _ ↦ hasSum_fintype _
  have h1 := hsig.tsum_eq.symm
  rw [tsum_eq_single ℓ] at h1
  · simp only [Function.comp_apply, sigmaShellEquiv_apply, hc _ q₀, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← shellDegeneracy_def] at h1
    have hne_g : (shellDegeneracy l m_B ℓ : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (by rw [shellDegeneracy_def]; exact Fintype.card_pos_iff.mpr ⟨p₀⟩)).ne'
    rw [hc p₀ q₀]
    exact mul_left_cancel₀ hne_g (h1.symm.trans (mul_inv_cancel₀ hne_g).symm)
  · intro ℓ' hℓ'
    refine Finset.sum_eq_zero fun p' _ ↦ ?_
    simp only [Function.comp_apply, sigmaShellEquiv_apply]
    have hne : l p'.1.1 + p'.1.2.1 ≠ l q₀.1.1 + q₀.1.2.1 := by rw [p'.2, q₀.2]; exact hℓ'
    rw [hsel p'.1 q₀.1 hne, norm_zero, zero_pow two_ne_zero]

private def dftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ ((Real.sqrt n : ℝ)⁻¹ : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / n)

private lemma dftMatrix_conjTranspose_mul_self (n : ℕ) : (dftMatrix n)ᴴ * dftMatrix n = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext a; exact Fin.elim0 a
  · ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    let m : ℤ := (b.1 : ℤ) - (a.1 : ℤ)
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / n)
    have hterm : ∀ k : Fin n,
        (dftMatrix n)ᴴ a k * dftMatrix n k b = ((n : ℝ)⁻¹ : ℂ) * ω ^ k.1 := fun k ↦ by
      simp only [Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply, star_mul',
        RCLike.star_def, ← Complex.exp_conj]
      have hcs : (starRingEnd ℂ) (((Real.sqrt n : ℝ)⁻¹ : ℂ)) = ((Real.sqrt n : ℝ)⁻¹ : ℂ) := by
        rw [map_inv₀, Complex.conj_ofReal]
      have hca : (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((k.1 * a.1 : ℕ) : ℂ) / n) =
          -(2 * Real.pi * Complex.I * ((k.1 * a.1 : ℕ) : ℂ) / n) := by
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]; ring
      have hsq : (((Real.sqrt n : ℝ)⁻¹ : ℂ) * ((Real.sqrt n : ℝ)⁻¹ : ℂ)) = ((n : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn_pos.le,
          Complex.ofReal_inv]
      have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((k.1 * a.1 : ℕ) : ℂ) / n)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k.1 * b.1 : ℕ) : ℂ) / n) = ω ^ k.1 := by
        rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; simp only [m]; push_cast; ring
      rw [hcs, hca, mul_mul_mul_comm, hsq, hexp]
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ ω ^ k) n]
    by_cases hab : a = b
    · subst hab; simp [ω, m, hn_ne]
    · simp only [hab, ↓reduceIte]
      have hω_ne : ω ≠ 1 := fun h1 ↦ by
        obtain ⟨k_int, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        have heq_z : m = k_int * (n : ℤ) := Int.cast_injective <| mul_left_cancel₀ hpi <| by
          have hk' := congrArg (· * (n : ℂ)) hk
          rw [div_mul_cancel₀ _ hn_ne] at hk'; push_cast; linear_combination hk'
        have ha_lt : (a.1 : ℤ) < n := Nat.cast_lt.mpr a.2
        have hb_lt : (b.1 : ℤ) < n := Nat.cast_lt.mpr b.2
        have hk0 : k_int = 0 := by
          by_contra hk_ne
          rcases lt_or_gt_of_ne hk_ne with hneg | hpos
          · nlinarith [Int.le_sub_one_of_lt hneg, show m = (b.1 : ℤ) - (a.1 : ℤ) from rfl]
          · nlinarith [show (1 : ℤ) ≤ k_int from hpos, show m = (b.1 : ℤ) - (a.1 : ℤ) from rfl]
        rw [hk0, zero_mul] at heq_z
        change (b.1 : ℤ) - (a.1 : ℤ) = 0 at heq_z
        exact hab (Fin.ext (by omega))
      have hω_pow : ω ^ n = 1 := by
        dsimp only [ω]; rw [← Complex.exp_nat_mul]
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / n) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hn_ne]
        exact harg ▸ Complex.exp_eq_one_iff.mpr ⟨m, rfl⟩
      rw [geom_sum_eq hω_ne n, hω_pow, sub_self, zero_div, mul_zero]

private lemma dftMatrix_norm_sq {n : ℕ} (a b : Fin n) : ‖dftMatrix n a b‖ ^ 2 = (n : ℝ)⁻¹ := by
  simp only [dftMatrix, Matrix.of_apply, norm_mul, mul_pow]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / n =
      (((2 * Real.pi * (a.1 * b.1 : ℕ) / n : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg n)]

private def shellDftUnitary (α : Type*) [Fintype α] [DecidableEq α] : Matrix.unitaryGroup α ℂ :=
  let e := Fintype.equivFin α
  ⟨Matrix.submatrix (dftMatrix (Fintype.card α)) e e, by
    rw [Matrix.mem_unitaryGroup_iff']; ext p q
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : (∑ j : α, star (dftMatrix (Fintype.card α) (e j) (e p)) *
          dftMatrix (Fintype.card α) (e j) (e q)) =
        ∑ k : Fin (Fintype.card α),
          star (dftMatrix (Fintype.card α) k (e p)) * dftMatrix (Fintype.card α) k (e q) :=
      e.sum_comp fun k ↦
        star (dftMatrix (Fintype.card α) k (e p)) * dftMatrix (Fintype.card α) k (e q)
    rw [hsum]
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff]
      using congrFun (congrFun (dftMatrix_conjTranspose_mul_self (Fintype.card α)) (e p)) (e q)⟩

private lemma shellDftUnitary_norm_sq {α : Type*} [Fintype α] [DecidableEq α] (p q : α) :
    ‖(shellDftUnitary α : Matrix α α ℂ) p q‖ ^ 2 = (Fintype.card α : ℝ)⁻¹ :=
  dftMatrix_norm_sq (Fintype.equivFin α p) (Fintype.equivFin α q)

/-- Constructive existence of a uniform thermal process `(G)` on `H_AB` via discrete Fourier
transform unitaries on every integer total-energy shell. -/
theorem exists_uniformThermalProcess [NeZero d] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hη : ∀ k : ℕ, η k = (k : ℝ) / N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) :
    ∃ U : H_AB ≃ₗᵢ[ℂ] H_AB, IsUniformThermalProcess ε η l ψAB U := by
  refine ⟨unitaryOfShellUnitaries ψAB l (fun ℓ ↦ shellDftUnitary (ShellIdx l m_B ℓ)),
    isThermalProcess_unitaryOfShellUnitaries hN hη hε ψAB _, fun ℓ p q ↦ ?_⟩
  rw [inner_unitaryOfShellUnitaries_shell, shellDftUnitary_norm_sq, shellDegeneracy_def]

/-- Infinite product Haar probability measure `(R)` over independent shell unitaries
`\prod_{\ell=0}^\infty \mathrm{U}(\mathrm{ShellIdx}\, l\, m_{\mathrm{B}}\, \ell)`. -/
def infiniteHaarShellMeasure {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ) :
    Measure (∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) :=
  Measure.infinitePi fun ℓ : ℕ ↦ TauCeti.haarProb (Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ)

theorem infiniteHaarShellMeasure_def {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ) :
    infiniteHaarShellMeasure l m_B =
      Measure.infinitePi fun ℓ : ℕ ↦
        TauCeti.haarProb (Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) := by rfl

instance isProbabilityMeasure_infiniteHaarShellMeasure {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ) :
    IsProbabilityMeasure (infiniteHaarShellMeasure l m_B) := by
  rw [infiniteHaarShellMeasure_def]; infer_instance

/-- Under `infiniteHaarShellMeasure`, the expected squared modulus of any shell matrix entry
`|(V \ell)_{p, q}|^2` equals `(shellDegeneracy l m_B ℓ : ℝ)⁻¹`. -/
theorem integral_infiniteHaarShellMeasure_normSq {d : ℕ} (l : Fin d → ℕ) (m_B : ℕ)
    (ℓ : ℕ) (p q : ShellIdx l m_B ℓ) :
    (∫ V, ‖(V ℓ : Matrix (ShellIdx l m_B ℓ) (ShellIdx l m_B ℓ) ℂ) p q‖ ^ 2
      ∂infiniteHaarShellMeasure l m_B) = (shellDegeneracy l m_B ℓ : ℝ)⁻¹ := by
  have : Nonempty (ShellIdx l m_B ℓ) := ⟨p⟩
  have hcont : Continuous
      (fun U : Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ ↦ ‖(U : Matrix _ _ ℂ) p q‖ ^ 2) :=
    (continuous_subtype_val.matrix_elem p q).norm.pow 2
  have hmap := Measure.infinitePi_map_eval
    (μ := fun k : ℕ ↦ TauCeti.haarProb (Matrix.unitaryGroup (ShellIdx l m_B k) ℂ)) ℓ
  have h1 := integral_map (μ := infiniteHaarShellMeasure l m_B)
    (measurable_pi_apply ℓ).aemeasurable hcont.aestronglyMeasurable
  rw [infiniteHaarShellMeasure_def, hmap] at h1
  exact h1.symm.trans ((Matrix.integral_haarProb_unitaryGroup_normSq p q).trans
    (by rw [shellDegeneracy_def]))

end UniformAndHaar

/-! ### 3. Infinite-Bath Reduced Thermal Quantum Channel -/

section ReducedChannel

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

private lemma operatorTrace_smul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).operatorTrace = c * T.operatorTrace := by
  rw [ContinuousLinearMap.operatorTrace_def, ContinuousLinearMap.operatorTrace_def]
  simp only [smul_apply, inner_smul_right, tsum_mul_left]

private lemma operatorTrace_sum_clm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, f i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    (∑ i ∈ s, f i).operatorTrace = ∑ i ∈ s, (f i).operatorTrace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContinuousLinearMap.operatorTrace_def]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass (hf a (Finset.mem_insert_self a s))
        (Submodule.sum_mem _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [CompleteSpace H_AB] in
private lemma liftSystemOp_sum {ι : Type*}
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    liftSystemOp ψAB (∑ i ∈ s, f i) = ∑ i ∈ s, liftSystemOp ψAB (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, liftSystemOp_add, ih]

/-- Reduced thermal quantum channel `\Phi_\beta(X) = \mathrm{Tr}_{\mathrm{B}}(U (X \otimes`
`\tau_\beta) U^*)` induced on `d × d` system matrices by a joint unitary `U`. -/
def thermometerChannel (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := Matrix.of fun i j ↦
    (liftSystemOp ψAB (Matrix.single j i (1 : ℂ)) ∘L
      (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)).operatorTrace
  map_add' X Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.add_apply]
    let L := liftSystemOp ψAB (Matrix.single j i (1 : ℂ))
    let post (Z : Matrix (Fin d) (Fin d) ℂ) := U.toLinearIsometry.toContinuousLinearMap ∘L
      jointProductState ψAB Z η β ∘L U.symm.toLinearIsometry.toContinuousLinearMap
    have hsplit : L ∘L post (X + Y) = (L ∘L post X) + (L ∘L post Y) := by
      ext x; simp [post, jointProductState_add]
    exact hsplit ▸ ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (liftSystemOp_comp_mem_traceClass ψAB _ (postInteraction_mem_traceClass ψAB U X η β))
      (liftSystemOp_comp_mem_traceClass ψAB _ (postInteraction_mem_traceClass ψAB U Y η β))
  map_smul' c X := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    let L := liftSystemOp ψAB (Matrix.single j i (1 : ℂ))
    let post (Z : Matrix (Fin d) (Fin d) ℂ) := U.toLinearIsometry.toContinuousLinearMap ∘L
      jointProductState ψAB Z η β ∘L U.symm.toLinearIsometry.toContinuousLinearMap
    have hsmul : L ∘L post (c • X) = c • (L ∘L post X) := by
      ext x; simp [post, jointProductState_smul]
    rw [hsmul, operatorTrace_smul_clm]

theorem thermometerChannel_apply (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    thermometerChannel ψAB η U β X i j =
      (liftSystemOp ψAB (Matrix.single j i (1 : ℂ)) ∘L
        (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap)).operatorTrace := by rfl

/-- Bath-basis partial-trace series representation of the matrix entries of `thermometerChannel`. -/
theorem thermometerChannel_apply_eq_tsum (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    thermometerChannel ψAB η U β X i j =
      ∑' p : ℕ × Fin m_B,
        ⟪ψAB (i, p), (U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB (j, p))⟫_ℂ := by
  rw [thermometerChannel_apply]
  exact operatorTrace_liftSystemOp_single_comp ψAB (postInteraction_mem_traceClass ψAB U X η β) i j

/-- Positivity of the reduced thermal quantum channel `thermometerChannel`. -/
theorem isPositiveMap_thermometerChannel (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) :
    Matrix.IsPositiveMap (thermometerChannel ψAB η U β) := by
  rw [Matrix.isPositiveMap_iff]; intro X hX
  let σ₀ := jointProductState ψAB X η β
  let Uc := U.toLinearIsometry.toContinuousLinearMap
  let Us := U.symm.toLinearIsometry.toContinuousLinearMap
  let σ := Uc ∘L σ₀ ∘L Us
  have hσ_tc := postInteraction_mem_traceClass ψAB U X η β
  have hpos₀ := isPositive_jointProductState ψAB hX η β
  have hadj_Uc : ContinuousLinearMap.adjoint Uc = Us := by
    refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff Us Uc).mpr fun x y ↦ ?_)
    change ⟪U.symm x, y⟫_ℂ = ⟪x, U y⟫_ℂ
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]
  have hσ_sa : ContinuousLinearMap.adjoint σ = σ := by
    dsimp only [σ, σ₀]
    have hadj_Us : ContinuousLinearMap.adjoint Us = Uc := by
      rw [← hadj_Uc, ContinuousLinearMap.adjoint_adjoint]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hadj_Uc, hadj_Us,
      adjoint_jointProductState, hX.isHermitian.eq, ContinuousLinearMap.comp_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, thermometerChannel_apply_eq_tsum,
      thermometerChannel_apply_eq_tsum, RCLike.star_def]
    have hs := summable_inner_slice_of_mem_traceClass ψAB hσ_tc j i
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∑' p : ℕ × Fin m_B, ⟪ψAB (j, p), σ (ψAB (i, p))⟫_ℂ) = _
    rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).map_tsum hs]
    refine tsum_congr fun p ↦ ?_
    rw [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, inner_conj_symm,
      ← ContinuousLinearMap.adjoint_inner_left, hσ_sa]
  · let w : ℕ × Fin m_B → H_AB := fun p ↦ ∑ i : Fin d, v i • ψAB (i, p)
    have hquad_eq : ∀ p : ℕ × Fin m_B,
        (∑ i : Fin d, ∑ j : Fin d, star (v i) * (⟪ψAB (i, p), σ (ψAB (j, p))⟫_ℂ * v j)) =
          ⟪w p, σ (w p)⟫_ℂ := fun p ↦ by
      simp only [w, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        RCLike.star_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_ij : ∀ i j : Fin d,
        Summable fun p : ℕ × Fin m_B ↦ star (v i) * (⟪ψAB (i, p), σ (ψAB (j, p))⟫_ℂ * v j) :=
      fun i j ↦ ((summable_inner_slice_of_mem_traceClass ψAB hσ_tc i j).mul_right (v j)).mul_left _
    have hsum_w : Summable fun p : ℕ × Fin m_B ↦ ⟪w p, σ (w p)⟫_ℂ :=
      (summable_sum fun i _ ↦ summable_sum fun j _ ↦ hsum_ij i j).congr hquad_eq
    have hdot : star v ⬝ᵥ (thermometerChannel ψAB η U β X).mulVec v =
        ∑' p : ℕ × Fin m_B, ⟪w p, σ (w p)⟫_ℂ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      have hlhs : (∑ i : Fin d, ∑ j : Fin d,
            star (v i) * (thermometerChannel ψAB η U β X i j * v j)) =
          ∑ i : Fin d, ∑' p : ℕ × Fin m_B, ∑ j : Fin d,
            star (v i) * (⟪ψAB (i, p), σ (ψAB (j, p))⟫_ℂ * v j) :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ by
          rw [thermometerChannel_apply_eq_tsum, ← tsum_mul_right, ← tsum_mul_left]).trans
          (Summable.tsum_finsetSum fun j _ ↦ hsum_ij i j).symm
      rw [hlhs, ← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsum_ij i j]
      exact tsum_congr hquad_eq
    have hreal : ∀ p : ℕ × Fin m_B,
        ⟪w p, σ (w p)⟫_ℂ = ((RCLike.re ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ : ℝ) : ℂ) := fun p ↦ by
      have heq_inner : ⟪w p, σ (w p)⟫_ℂ = ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ := by
        change ⟪w p, U (σ₀ (U.symm (w p)))⟫_ℂ = ⟪U.symm (w p), σ₀ (U.symm (w p))⟫_ℂ
        rw [← U.inner_map_map (U.symm (w p)) _, U.apply_symm_apply]
      have hconj : star ⟪w p, σ (w p)⟫_ℂ = ⟪w p, σ (w p)⟫_ℂ := by
        rw [RCLike.star_def, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hσ_sa]
      rw [RCLike.star_def, Complex.conj_eq_iff_re] at hconj
      rw [← hconj, heq_inner]; rfl
    have hsum_re : Summable fun p : ℕ × Fin m_B ↦ RCLike.re ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ :=
      ((RCLike.reCLM (K := ℂ)).summable hsum_w).congr fun p ↦ by
        rw [RCLike.reCLM_apply, hreal p]; exact Complex.ofReal_re _
    have hnn : ∀ p : ℕ × Fin m_B, 0 ≤ RCLike.re ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ := fun p ↦
      hpos₀.re_inner_self_nonneg (Us (w p))
    rw [hdot, show (fun p ↦ ⟪w p, σ (w p)⟫_ℂ) =
        fun p ↦ Complex.ofRealCLM (RCLike.re ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ) from funext hreal,
      ← Complex.ofRealCLM.map_tsum hsum_re]
    change 0 ≤ ((∑' p, RCLike.re ⟪Us (w p), σ₀ (Us (w p))⟫_ℂ : ℝ) : ℂ)
    rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨tsum_nonneg hnn, rfl⟩

/-- Trace preservation of `thermometerChannel` when `m_B > 0` and the bath Boltzmann series
converges. -/
theorem isTracePreservingMap_thermometerChannel [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {η : ℕ → ℝ}
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) {β : ℝ} (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    Matrix.IsTracePreservingMap (thermometerChannel ψAB η U β) := by
  rw [Matrix.isTracePreservingMap_iff]; intro X
  let σ := U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB X η β ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hσ_tc := postInteraction_mem_traceClass ψAB U X η β
  rw [Matrix.trace]; simp only [Matrix.diag_apply, thermometerChannel_apply]
  rw [← operatorTrace_sum_clm Finset.univ _ fun i _ ↦ liftSystemOp_comp_mem_traceClass ψAB _ hσ_tc]
  have h1 : (∑ i : Fin d, Matrix.single i i (1 : ℂ)) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro i _ hia; simp [hia]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  have hsum_op : (∑ i : Fin d, liftSystemOp ψAB (Matrix.single i i (1 : ℂ)) ∘L σ) = σ := by
    have hl : (∑ i : Fin d, liftSystemOp ψAB (Matrix.single i i (1 : ℂ)) ∘L σ) =
        liftSystemOp ψAB (∑ i : Fin d, Matrix.single i i (1 : ℂ)) ∘L σ := by
      rw [liftSystemOp_sum]; ext x; simp
    rw [hl, h1, liftSystemOp_one, ContinuousLinearMap.id_comp]
  rw [hsum_op, operatorTrace_postInteraction, operatorTrace_jointProductState ψAB X hsum]

/-- Invariance of the system Gibbs state `systemGibbs ε β` under `thermometerChannel` for any
thermal process `U`. -/
theorem thermometerChannel_systemGibbs [NeZero m_B] (ε : Fin d → ℝ) {η : ℕ → ℝ}
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) {β : ℝ} (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k)) :
    thermometerChannel ψAB η U β (systemGibbs ε β) = systemGibbs ε β := by
  ext i j
  rw [thermometerChannel_apply, postInteraction_systemGibbs_eq ε η ψAB hU β,
    liftSystemOp_comp_jointProductState, operatorTrace_jointProductState ψAB _ hsum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · intro r _ hrj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hrj]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Expression of the system energy flow `energyFlowA` via the reduced channel
`thermometerChannel`. -/
theorem energyFlowA_eq_trace_thermometerChannel (ε : Fin d → ℝ) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (U : H_AB ≃ₗᵢ[ℂ] H_AB)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    energyFlowA ε η ψAB U ρ β =
      RCLike.re (thermometerChannel ψAB η U β ρ * systemHamiltonianMatrix ε).trace -
        RCLike.re (ρ * systemHamiltonianMatrix ε).trace := by
  let σ := U.toLinearIsometry.toContinuousLinearMap ∘L jointProductState ψAB ρ η β ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hσ_tc := postInteraction_mem_traceClass ψAB U ρ η β
  have htr : (thermometerChannel ψAB η U β ρ * systemHamiltonianMatrix ε).trace =
      (σ ∘L liftSystemHamiltonian ε ψAB).operatorTrace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, systemHamiltonianMatrix_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, thermometerChannel_apply]
    have hsmul : ∀ i : Fin d,
        (liftSystemOp ψAB (Matrix.single i i (1 : ℂ)) ∘L σ).operatorTrace * (ε i : ℂ) =
        (liftSystemOp ψAB ((ε i : ℂ) • Matrix.single i i (1 : ℂ)) ∘L σ).operatorTrace :=
      fun i ↦ by
      have h1 : (liftSystemOp ψAB ((ε i : ℂ) • Matrix.single i i (1 : ℂ)) ∘L σ) =
          (ε i : ℂ) • (liftSystemOp ψAB (Matrix.single i i (1 : ℂ)) ∘L σ) := by
        rw [liftSystemOp_smul]; ext x; rfl
      rw [h1, operatorTrace_smul_clm, mul_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ hsmul i,
      ← operatorTrace_sum_clm Finset.univ _ fun i _ ↦ liftSystemOp_comp_mem_traceClass ψAB _ hσ_tc]
    have hmat : systemHamiltonianMatrix ε =
        ∑ i : Fin d, (ε i : ℂ) • Matrix.single i i (1 : ℂ) := by
      ext a b; simp only [systemHamiltonianMatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b]; · by_cases hab : a = b <;> simp [hab, eq_comm]
      · intro i _ hib; simp [hib]
      · exact fun hb ↦ (hb (Finset.mem_univ b)).elim
    have hH : (∑ i : Fin d, liftSystemOp ψAB ((ε i : ℂ) • Matrix.single i i (1 : ℂ)) ∘L σ) =
        liftSystemHamiltonian ε ψAB ∘L σ := by
      rw [liftSystemHamiltonian_def, hmat, liftSystemOp_sum]; ext x; simp
    rw [hH, ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hσ_tc
      (liftSystemHamiltonian ε ψAB)]
  rw [energyFlowA_def, htr]; rfl

end ReducedChannel

/-! ### 4. Associated Stochastic Matrix and Closed-Form Heat-Flow Reductions -/

section StochasticMatrix

variable {d m_B : ℕ} {H_AB : Type*} [NormedAddCommGroup H_AB] [InnerProductSpace ℂ H_AB]
  [CompleteSpace H_AB]

/-- Stochastic transition matrix `G` associated to `thermometerChannel` with entries
`G_{j, j'} = \mathrm{Re}\,\langle \psi_j^{\mathrm{A}} | \Phi_\beta(|\psi_{j'}^{\mathrm{A}}\rangle`
`\langle\psi_{j'}^{\mathrm{A}}|) | \psi_j^{\mathrm{A}} \rangle`. -/
def thermometerStochasticMatrix (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦ RCLike.re (thermometerChannel ψAB η U β (eigenstateDensity j') j j)

@[simp, grind =]
theorem thermometerStochasticMatrix_apply (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) :
    thermometerStochasticMatrix ψAB η U β j j' =
      RCLike.re (thermometerChannel ψAB η U β (eigenstateDensity j') j j) := by rfl

private lemma hasSum_inner_postInteraction_single
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j i' j' : Fin d) (p : ℕ × Fin m_B) :
    HasSum
      (fun p' : ℕ × Fin m_B ↦ (bathGibbsWeight m_B η β p'.1 : ℂ) *
        ⟪ψAB (j, p), U (ψAB (i', p'))⟫_ℂ * star ⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ)
      ⟪ψAB (j, p), (U.toLinearIsometry.toContinuousLinearMap ∘L
        jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB (j, p))⟫_ℂ := by
  have hadj : ⟪ψAB (j, p), (U.toLinearIsometry.toContinuousLinearMap ∘L
        jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB (j, p))⟫_ℂ =
      ⟪U.symm (ψAB (j, p)),
        jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β (U.symm (ψAB (j, p)))⟫_ℂ := by
    change ⟪ψAB (j, p), U (jointProductState ψAB (Matrix.single i' j' (1 : ℂ)) η β
      (U.symm (ψAB (j, p))))⟫_ℂ = _
    rw [← U.inner_map_map (U.symm (ψAB (j, p))) _, U.apply_symm_apply]
  rw [hadj]
  refine (hasSum_inner_jointProductState_single ψAB i' j' η β
    (U.symm (ψAB (j, p))) (U.symm (ψAB (j, p)))).congr_fun fun p' ↦ ?_
  have h1 : ⟪U.symm (ψAB (j, p)), ψAB (i', p')⟫_ℂ = ⟪ψAB (j, p), U (ψAB (i', p'))⟫_ℂ := by
    rw [← U.inner_map_map (U.symm (ψAB (j, p))) (ψAB (i', p')), U.apply_symm_apply]
  have h2 : ⟪ψAB (j', p'), U.symm (ψAB (j, p))⟫_ℂ = star ⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ := by
    rw [← U.inner_map_map (ψAB (j', p')) (U.symm (ψAB (j, p))), U.apply_symm_apply,
      RCLike.star_def, inner_conj_symm]
  rw [h1, h2]

private lemma hasSum_re_postInteraction_diag
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) (p : ℕ × Fin m_B) :
    HasSum
      (fun p' : ℕ × Fin m_B ↦ bathGibbsWeight m_B η β p'.1 * ‖⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ‖ ^ 2)
      (RCLike.re ⟪ψAB (j, p), (U.toLinearIsometry.toContinuousLinearMap ∘L
        jointProductState ψAB (Matrix.single j' j' (1 : ℂ)) η β ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) (ψAB (j, p))⟫_ℂ) := by
  refine ((hasSum_inner_postInteraction_single ψAB η U β j j' j' p).mapL
    (RCLike.reCLM (K := ℂ))).congr_fun fun p' ↦ ?_
  have hprod : (bathGibbsWeight m_B η β p'.1 : ℂ) *
        ⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ * star ⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ =
      ((bathGibbsWeight m_B η β p'.1 * ‖⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [RCLike.reCLM_apply, hprod]; exact Complex.ofReal_re _

/-- Series expansion of `thermometerStochasticMatrix` over initial and final bath eigenstates. -/
theorem thermometerStochasticMatrix_eq_tsum (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) :
    thermometerStochasticMatrix ψAB η U β j j' =
      ∑' p : ℕ × Fin m_B, ∑' p' : ℕ × Fin m_B,
        bathGibbsWeight m_B η β p'.1 * ‖⟪ψAB (j, p), U (ψAB (j', p'))⟫_ℂ‖ ^ 2 := by
  rw [thermometerStochasticMatrix_apply, thermometerChannel_apply_eq_tsum, eigenstateDensity_def]
  have hs_p := summable_inner_slice_of_mem_traceClass ψAB
    (postInteraction_mem_traceClass ψAB U (Matrix.single j' j' (1 : ℂ)) η β) j j
  change (RCLike.reCLM (K := ℂ)) (∑' p : ℕ × Fin m_B, _) = _
  rw [(RCLike.reCLM (K := ℂ)).map_tsum hs_p]
  exact tsum_congr fun p ↦ (hasSum_re_postInteraction_diag ψAB η U β j j' p).tsum_eq.symm

private lemma summable_thermometerStochasticMatrix_prod
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) :
    Summable fun pp' : (ℕ × Fin m_B) × (ℕ × Fin m_B) ↦
      bathGibbsWeight m_B η β pp'.2.1 * ‖⟪ψAB (j, pp'.1), U (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 := by
  refine (summable_prod_of_nonneg (f := fun pp' : (ℕ × Fin m_B) × (ℕ × Fin m_B) ↦
    bathGibbsWeight m_B η β pp'.2.1 * ‖⟪ψAB (j, pp'.1), U (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2)
    fun pp' ↦ mul_nonneg (bathGibbsWeight_nonneg m_B η β pp'.2.1) (sq_nonneg _)).mpr
    ⟨fun p ↦ (hasSum_re_postInteraction_diag ψAB η U β j j' p).summable, ?_⟩
  have hs_p := (RCLike.reCLM (K := ℂ)).summable (summable_inner_slice_of_mem_traceClass ψAB
    (postInteraction_mem_traceClass ψAB U (Matrix.single j' j' (1 : ℂ)) η β) j j)
  exact hs_p.congr fun p ↦ (hasSum_re_postInteraction_diag ψAB η U β j j' p).tsum_eq.symm

private lemma thermometerStochasticMatrix_eq_tsum_prod
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) :
    thermometerStochasticMatrix ψAB η U β j j' =
      ∑' pp' : (ℕ × Fin m_B) × (ℕ × Fin m_B),
        bathGibbsWeight m_B η β pp'.2.1 * ‖⟪ψAB (j, pp'.1), U (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 := by
  rw [thermometerStochasticMatrix_eq_tsum,
    (summable_thermometerStochasticMatrix_prod ψAB η U β j j').tsum_prod]

/-- Non-negativity of all entries of `thermometerStochasticMatrix`. -/
theorem thermometerStochasticMatrix_nonneg (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (η : ℕ → ℝ) (U : H_AB ≃ₗᵢ[ℂ] H_AB) (β : ℝ) (j j' : Fin d) :
    0 ≤ thermometerStochasticMatrix ψAB η U β j j' := by
  rw [thermometerStochasticMatrix_eq_tsum_prod]
  exact tsum_nonneg fun pp' ↦ mul_nonneg (bathGibbsWeight_nonneg m_B η β pp'.2.1) (sq_nonneg _)

/-- Column-stochasticity `\sum_j G_{j, j'} = 1` of `thermometerStochasticMatrix` when `m_B > 0`
and the bath Boltzmann series converges. -/
theorem sum_thermometerStochasticMatrix_col [NeZero m_B]
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {η : ℕ → ℝ}
    (U : H_AB ≃ₗᵢ[ℂ] H_AB) {β : ℝ} (hsum : Summable fun k : ℕ ↦ Real.exp (-β * η k))
    (j' : Fin d) :
    ∑ j : Fin d, thermometerStochasticMatrix ψAB η U β j j' = 1 := by
  have htp := Matrix.isTracePreservingMap_iff.mp
    (isTracePreservingMap_thermometerChannel ψAB U hsum) (eigenstateDensity j')
  rw [(isDensityMatrix_eigenstateDensity j').trace] at htp
  simpa [Matrix.trace, ← RCLike.reCLM_apply, map_sum] using congrArg RCLike.re htp

/-- Under non-degenerate system energies (`Function.Injective ε`) and any thermal process `U`, the
post-interaction populations `population (thermometerChannel ... ρ)` evolve linearly via
`thermometerStochasticMatrix`. -/
theorem population_thermometerChannel_eq_stochasticMatrix {ε : Fin d → ℝ}
    (hε_inj : Function.Injective ε) (η : ℕ → ℝ)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) (j : Fin d) :
    population (thermometerChannel ψAB η U β ρ) j =
      ∑ j' : Fin d, thermometerStochasticMatrix ψAB η U β j j' * population ρ j' := by
  have hoff : ∀ {i' j' : Fin d}, i' ≠ j' →
      thermometerChannel ψAB η U β (Matrix.single i' j' (1 : ℂ)) j j = 0 := by
    intro i' j' hij; rw [thermometerChannel_apply_eq_tsum]
    refine (tsum_congr fun p ↦ ?_).trans tsum_zero
    refine (hasSum_inner_postInteraction_single ψAB η U β j i' j' p).unique ?_
    convert hasSum_zero using 2 with p'
    by_cases he1 : ε j + η p.1 = ε i' + η p'.1
    · have he2 : ε j + η p.1 ≠ ε j' + η p'.1 := fun h2 ↦
        hij (hε_inj (add_right_cancel (he1.symm.trans h2)))
      rw [hU.inner_basis_eq_zero_of_ne (p := (j, p)) (q := (j', p')) he2, star_zero, mul_zero]
    · rw [hU.inner_basis_eq_zero_of_ne (p := (j, p)) (q := (i', p')) he1, mul_zero, zero_mul]
  have hρ_sum : ρ = ∑ i' : Fin d, ∑ j' : Fin d, ρ i' j' • Matrix.single i' j' (1 : ℂ) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j' _ hj'; simp [hj']
      · exact fun hb ↦ (hb (Finset.mem_univ b)).elim
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  have hdiag_im : ∀ j' : Fin d,
      (thermometerChannel ψAB η U β (eigenstateDensity j') j j).im = 0 := fun j' ↦ by
    have hherm := (isPositiveMap_thermometerChannel ψAB η U β).isHermitian
      (isDensityMatrix_eigenstateDensity j').posSemidef.isHermitian
    have h := congrFun (congrFun hherm.eq j) j
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_eq_iff_im] at h; exact h
  rw [population_apply]; conv_lhs => rw [hρ_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_eq_single j']
  · rw [← eigenstateDensity_def, Complex.mul_re, hdiag_im j', mul_zero, sub_zero,
      population_apply, thermometerStochasticMatrix_apply, RCLike.re_eq_complex_re]; ring
  · intro i' _ hi'; rw [hoff hi', mul_zero, Complex.zero_re]
  · exact fun hj' ↦ (hj' (Finset.mem_univ j')).elim

/-- Stochastic-matrix representation `Q_{\mathrm{A}}(\beta) = \vec\varepsilon \cdot G \vec p -`
`\vec\varepsilon \cdot \vec p` for any thermal process `U` under non-degenerate
system energies `Function.Injective ε`. -/
theorem energyFlowA_eq_stochasticMatrix {ε : Fin d → ℝ} (hε_inj : Function.Injective ε)
    (η : ℕ → ℝ) (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsThermalProcess ε η ψAB U) (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    energyFlowA ε η ψAB U ρ β =
      (∑ j : Fin d, ∑ j' : Fin d,
          ε j * thermometerStochasticMatrix ψAB η U β j j' * population ρ j') -
        ∑ j : Fin d, ε j * population ρ j := by
  have htr_re : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      RCLike.re (M * systemHamiltonianMatrix ε).trace = ∑ j : Fin d, ε j * population M j := by
    intro M; change ((M * systemHamiltonianMatrix ε).trace).re = _
    rw [Matrix.trace, Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, systemHamiltonianMatrix_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, population_apply]; ring
  rw [energyFlowA_eq_trace_thermometerChannel, htr_re, htr_re]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [population_thermometerChannel_eq_stochasticMatrix hε_inj η ψAB hU ρ β j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ ↦ by ring

private lemma commensurate_l_props [NeZero d] {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ}
    (hS : IsCommensurateSpectrum ε η N) {l : Fin d → ℕ}
    (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N) :
    StrictMono l ∧ l 0 = 0 := by
  obtain ⟨hN, _, _⟩ := isCommensurateSpectrum_iff.mp hS
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · have hlt : ε i < ε j := hS.strictMono hij
    rw [hε i, hε j, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hN_pos] at hlt
    exact_mod_cast hlt
  · have h0 := hε 0
    have hdiv : (l 0 : ℝ) / (N : ℝ) = 0 := by linarith
    exact_mod_cast (div_eq_zero_iff.mp hdiv).resolve_right hN_pos.ne'

private lemma sum_Ico_one_sub_mul_pow (q : ℝ) (a : ℕ) :
    ∀ b : ℕ, a ≤ b → (∑ ℓ ∈ Finset.Ico a b, (1 - q) * q ^ ℓ) = q ^ a - q ^ b := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih, pow_succ]; ring

private lemma sum_Ico_shells_eq {d : ℕ} [NeZero d] {l : Fin d → ℕ} (hl : StrictMono l)
    (f : ℕ → ℝ) (j₀ : Fin d) :
    (∑ ℓ ∈ Finset.Ico (l j₀) (l ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩), f ℓ) =
      ∑ s : Fin d,
        if h : j₀.1 ≤ s.1 ∧ s.1 + 1 < d then
          ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩), f ℓ
        else 0 := by
  have hstep : ∀ (k : ℕ) (hk : k < d), j₀.1 ≤ k →
      (∑ ℓ ∈ Finset.Ico (l j₀) (l ⟨k, hk⟩), f ℓ) =
        ∑ s : Fin d,
          if h : j₀.1 ≤ s.1 ∧ s.1 < k then
            ∑ ℓ ∈ Finset.Ico (l s)
              (l ⟨s.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right h.2 1) hk⟩), f ℓ
          else 0 := by
    intro k hk hjk
    induction k, hjk using Nat.le_induction with
    | base =>
      have hj₀ : (⟨j₀.1, hk⟩ : Fin d) = j₀ := Fin.ext rfl
      rw [hj₀, Finset.Ico_self, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun s _ ↦ by split_ifs with h <;> [omega; rfl]).symm
    | succ m hjm ih =>
      have hm_lt : m < d := Nat.lt_of_succ_lt hk
      have hle1 : l j₀ ≤ l ⟨m, hm_lt⟩ := hl.monotone (Fin.le_def.mpr hjm)
      have hle2 : l ⟨m, hm_lt⟩ ≤ l ⟨m + 1, hk⟩ := hl.monotone (by simp [Fin.le_def])
      rw [← Finset.sum_Ico_consecutive f hle1 hle2, ih hm_lt]
      let sm : Fin d := ⟨m, hm_lt⟩
      let F_lo : Fin d → ℝ := fun s ↦ if h : j₀.1 ≤ s.1 ∧ s.1 < m then
        ∑ ℓ ∈ Finset.Ico (l s)
          (l ⟨s.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right h.2 1) hm_lt⟩), f ℓ else 0
      let F_hi : Fin d → ℝ := fun s ↦ if h : j₀.1 ≤ s.1 ∧ s.1 < m + 1 then
        ∑ ℓ ∈ Finset.Ico (l s)
          (l ⟨s.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right h.2 1) hk⟩), f ℓ else 0
      change (∑ s : Fin d, F_lo s) + ∑ ℓ ∈ Finset.Ico (l sm) (l ⟨m + 1, hk⟩), f ℓ =
        ∑ s : Fin d, F_hi s
      rw [← Finset.sum_erase_add Finset.univ F_lo (Finset.mem_univ sm),
        ← Finset.sum_erase_add Finset.univ F_hi (Finset.mem_univ sm)]
      have hsm_lo : F_lo sm = 0 := by simp [F_lo, sm]
      have hsm_hi : F_hi sm = ∑ ℓ ∈ Finset.Ico (l sm) (l ⟨m + 1, hk⟩), f ℓ := by
        dsimp only [F_hi, sm]
        split_ifs with h
        · rfl
        · exact (h ⟨hjm, Nat.lt_succ_self m⟩).elim
      rw [hsm_lo, add_zero, hsm_hi]
      congr 1
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_ne : s.1 ≠ m := fun he ↦ (Finset.mem_erase.mp hs).1 (Fin.ext he)
      dsimp only [F_lo, F_hi]
      split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]
  rw [hstep (d - 1) (Nat.sub_lt (NeZero.pos d) Nat.one_pos) (Nat.le_sub_one_of_lt j₀.2)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hd_pos : 0 < d := NeZero.pos d
  split_ifs with h1 h2 <;> [rfl; omega; omega; rfl]

private lemma tsum_eq_sum_range_add_tsum_add {g : ℕ → ℝ} (hg : Summable g) (L : ℕ) :
    (∑' ℓ : ℕ, g ℓ) = (∑ ℓ ∈ Finset.range L, g ℓ) + ∑' k : ℕ, g (k + L) :=
  ((hg.comp_injective (add_left_injective L)).hasSum.sum_range_add).tsum_eq

/-- Under uniformity `(G)`, `IsCommensurateSpectrum`, `m_B > 0`, and `0 < \beta`, the stochastic
matrix `thermometerStochasticMatrix` equals the upper-triangular-shell closed form `\label{33}`. -/
theorem thermometerStochasticMatrix_eq_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) {β : ℝ} (hβ : 0 < β) (j j' : Fin d) :
    thermometerStochasticMatrix ψAB η U β j j' =
      Real.exp (β * ε j') *
        ((∑ s : Fin d,
            if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
              ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩))
            else 0) +
          ((d : ℝ)⁻¹) * Real.exp (-β * ε ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩)) := by
  obtain ⟨hN, hη, _⟩ := isCommensurateSpectrum_iff.mp hS
  obtain ⟨hl_mono, _⟩ := commensurate_l_props hS hε
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_ne : (m_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m_B)
  have hsel := (isThermalProcess_iff_shell_inner_eq_zero hN hη hε ψAB U).mp hU.isThermalProcess
  let j₀ : Fin d := max j j'
  let S_ℓ : Set ℕ := {ℓ : ℕ | l j₀ ≤ ℓ}
  let S_pair : Set ((ℕ × Fin m_B) × (ℕ × Fin m_B)) := {pp' | l j + pp'.1.1 = l j' + pp'.2.1}
  let pairEquiv : S_ℓ × (Fin m_B × Fin m_B) ≃ S_pair :=
    { toFun := fun x ↦ ⟨((x.1.1 - l j, x.2.1), (x.1.1 - l j', x.2.2)), by
        have hj : l j ≤ x.1.1 := le_trans (hl_mono.monotone (le_max_left j j')) x.1.2
        have hj' : l j' ≤ x.1.1 := le_trans (hl_mono.monotone (le_max_right j j')) x.1.2
        change l j + (x.1.1 - l j) = l j' + (x.1.1 - l j'); omega⟩
      invFun := fun y ↦ ⟨⟨l j + y.1.1.1, by
        change l j₀ ≤ l j + y.1.1.1
        rcases le_total j j' with hle | hle
        · have hm : j₀ = j' := max_eq_right hle
          have hy : l j + y.1.1.1 = l j' + y.1.2.1 := y.2
          rw [hm, hy]; omega
        · have hm : j₀ = j := max_eq_left hle
          rw [hm]; omega⟩, (y.1.1.2, y.1.2.2)⟩
      left_inv := fun ⟨⟨ℓ, hℓ⟩, ⟨m, m'⟩⟩ ↦ by
        have hj : l j ≤ ℓ := le_trans (hl_mono.monotone (le_max_left j j')) hℓ
        exact Prod.ext (Subtype.ext (by dsimp only; omega)) rfl
      right_inv := fun ⟨⟨⟨k, m⟩, ⟨k', m'⟩⟩, hy⟩ ↦ by
        have hy' : l j + k = l j' + k' := hy
        exact Subtype.ext (Prod.ext (Prod.ext (by dsimp only; omega) rfl)
          (Prod.ext (by dsimp only; omega) rfl)) }
  have hsum_prod := summable_thermometerStochasticMatrix_prod ψAB η U β j j'
  rw [thermometerStochasticMatrix_eq_tsum_prod]
  have hsupp : Function.support (fun pp' : (ℕ × Fin m_B) × (ℕ × Fin m_B) ↦
      bathGibbsWeight m_B η β pp'.2.1 *
        ‖⟪ψAB (j, pp'.1), U (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2) ⊆ S_pair := by
    intro pp' hmem
    by_contra hns
    apply hmem; dsimp only
    rw [hsel (j, pp'.1) (j', pp'.2) hns, norm_zero, zero_pow two_ne_zero, mul_zero]
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← pairEquiv.tsum_eq]
  have hon : (fun x : S_ℓ × (Fin m_B × Fin m_B) ↦
        bathGibbsWeight m_B η β (pairEquiv x).1.2.1 *
          ‖⟪ψAB (j, (pairEquiv x).1.1), U (ψAB (j', (pairEquiv x).1.2))⟫_ℂ‖ ^ 2) =
      fun x ↦ bathGibbsWeight m_B η β (x.1.1 - l j') * (shellDegeneracy l m_B x.1.1 : ℝ)⁻¹ := by
    ext ⟨⟨ℓ, hℓ⟩, ⟨m, m'⟩⟩
    have hj : l j ≤ ℓ := le_trans (hl_mono.monotone (le_max_left j j')) hℓ
    have hj' : l j' ≤ ℓ := le_trans (hl_mono.monotone (le_max_right j j')) hℓ
    let p_sh : ShellIdx l m_B ℓ := ⟨(j, (ℓ - l j, m)), Nat.add_sub_of_le hj⟩
    let q_sh : ShellIdx l m_B ℓ := ⟨(j', (ℓ - l j', m')), Nat.add_sub_of_le hj'⟩
    change bathGibbsWeight m_B η β (ℓ - l j') * ‖⟪ψAB p_sh.1, U (ψAB q_sh.1)⟫_ℂ‖ ^ 2 = _
    rw [hU.norm_inner_sq_eq ℓ p_sh q_sh]
  have hsum_eqv : Summable (fun x : S_ℓ × (Fin m_B × Fin m_B) ↦
      bathGibbsWeight m_B η β (x.1.1 - l j') * (shellDegeneracy l m_B x.1.1 : ℝ)⁻¹) :=
    (hsum_prod.comp_injective (Subtype.val_injective.comp pairEquiv.injective)).congr
      (congrFun hon)
  rw [hon, hsum_eqv.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  let q_r : ℝ := Real.exp (-β / N)
  have hqr_lt : q_r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos hβ) hN_pos)
  let g : ℕ → ℝ := fun ℓ ↦
    if l j₀ ≤ ℓ then
      Real.exp (β * ε j') * Real.exp (-β * ε 0) *
        (Fintype.card {i : Fin d // l i ≤ ℓ} : ℝ)⁻¹ * ((1 - q_r) * q_r ^ ℓ)
    else 0
  have hterm_simp : ∀ ℓ : S_ℓ,
      ((m_B : ℝ) * (m_B : ℝ)) *
          (bathGibbsWeight m_B η β (ℓ.1 - l j') * (shellDegeneracy l m_B ℓ.1 : ℝ)⁻¹) = g ℓ.1 := by
    rintro ⟨ℓ, hℓ⟩
    have hj' : l j' ≤ ℓ := le_trans (hl_mono.monotone (le_max_right j j')) hℓ
    have hℓ' : l j₀ ≤ ℓ := hℓ
    simp only [g, hℓ', ↓reduceIte, bathGibbsWeight_eq_of_commensurate m_B hS hβ (ℓ - l j'),
      shellDegeneracy_eq_card_mul, Nat.cast_mul, mul_inv]
    have hexp : Real.exp (-β * ((ℓ - l j' : ℕ) : ℝ) / N) =
        Real.exp (β * ε j') * Real.exp (-β * ε 0) * q_r ^ ℓ := by
      rw [Nat.cast_sub hj', ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have hεj' := hε j'
      field_simp [hN_pos.ne'] at hεj' ⊢
      linarith
    rw [hexp]; dsimp only [q_r]; field_simp [hm_ne]
  have hsum_sub : Summable (fun ℓ : S_ℓ ↦ g ℓ.1) := by
    have hprod_nn := (summable_prod_of_nonneg (f := fun x : S_ℓ × (Fin m_B × Fin m_B) ↦
      bathGibbsWeight m_B η β (x.1.1 - l j') * (shellDegeneracy l m_B x.1.1 : ℝ)⁻¹)
      fun x ↦ mul_nonneg (bathGibbsWeight_nonneg _ _ _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))).mp hsum_eqv
    exact (hprod_nn.2.congr fun ℓ ↦ by simp [tsum_fintype, nsmul_eq_mul]).congr hterm_simp
  have hg_supp : Function.support g ⊆ S_ℓ := by
    intro ℓ hmem; change l j₀ ≤ ℓ
    by_contra hnot; exact hmem (by simp [g, hnot])
  have hg_sum : Summable g :=
    (Set.indicator_eq_self.mpr hg_supp) ▸
      (summable_subtype_iff_indicator (s := S_ℓ) (f := g)).mp hsum_sub
  rw [tsum_congr hterm_simp, tsum_subtype_eq_of_support_subset hg_supp]
  let d_last : Fin d := ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩
  let L_last : ℕ := l d_last
  have hj₀_le_last : l j₀ ≤ L_last :=
    hl_mono.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt j₀.2))
  rw [tsum_eq_sum_range_add_tsum_add hg_sum L_last]
  have hrange : (∑ ℓ ∈ Finset.range L_last, g ℓ) =
      Real.exp (β * ε j') * ∑ s : Fin d, if h : j₀.1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0 := by
    have hsplit_r : (∑ ℓ ∈ Finset.range L_last, g ℓ) = ∑ ℓ ∈ Finset.Ico (l j₀) L_last, g ℓ := by
      have hr_eq : Finset.range L_last = Finset.Ico 0 L_last := by ext; simp
      rw [hr_eq, ← Finset.sum_Ico_consecutive g (Nat.zero_le (l j₀)) hj₀_le_last,
        Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [g, Nat.not_le.mpr (Finset.mem_Ico.mp hℓ).2],
        zero_add]
    rw [hsplit_r, sum_Ico_shells_eq hl_mono g j₀, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · have hcard_s : ∀ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩),
          g ℓ = Real.exp (β * ε j') * Real.exp (-β * ε 0) * ((s.1 + 1 : ℝ)⁻¹) *
            ((1 - q_r) * q_r ^ ℓ) := fun ℓ hℓ ↦ by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hℓ
        have hj₀_ℓ : l j₀ ≤ ℓ := le_trans (hl_mono.monotone (Fin.le_def.mpr h.1)) hlo
        have hdeg := shellDegeneracy_eq_of_mem_Ico hl_mono m_B h.2 hlo hhi
        rw [shellDegeneracy_eq_card_mul] at hdeg
        have hcard := Nat.eq_of_mul_eq_mul_right (NeZero.pos m_B) hdeg
        simp only [g, hj₀_ℓ, ↓reduceIte, hcard, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_congr rfl hcard_s, ← Finset.mul_sum,
        sum_Ico_one_sub_mul_pow q_r (l s) (l ⟨s.1 + 1, h.2⟩)
          (hl_mono.monotone (by simp [Fin.le_def]))]
      have hexp_s : ∀ r : Fin d, Real.exp (-β * ε 0) * q_r ^ l r = Real.exp (-β * ε r) := fun r ↦ by
        dsimp only [q_r]; rw [← Real.exp_nat_mul, ← Real.exp_add, hε r]; congr 1; ring
      rw [← hexp_s s, ← hexp_s ⟨s.1 + 1, h.2⟩]; ring
    · simp
  have htail : (∑' k : ℕ, g (k + L_last)) =
      Real.exp (β * ε j') * (((d : ℝ)⁻¹) * Real.exp (-β * ε d_last)) := by
    have htail_eq : (fun k : ℕ ↦ g (k + L_last)) = fun k : ℕ ↦
        (Real.exp (β * ε j') * Real.exp (-β * ε 0) * (d : ℝ)⁻¹ *
          (1 - q_r) * q_r ^ L_last) * q_r ^ k := by
      ext k
      have hlo_last : L_last ≤ k + L_last := Nat.le_add_left L_last k
      have hdeg := shellDegeneracy_eq_of_le hl_mono m_B hlo_last
      rw [shellDegeneracy_eq_card_mul] at hdeg
      have hcard := Nat.eq_of_mul_eq_mul_right (NeZero.pos m_B) hdeg
      simp only [g, le_trans hj₀_le_last hlo_last, ↓reduceIte, hcard, pow_add]; ring
    have hqr_nn : 0 ≤ q_r := (Real.exp_pos _).le
    rw [htail_eq, tsum_mul_left, tsum_geometric_of_lt_one hqr_nn hqr_lt]
    have h1_ne : 1 - q_r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hqr_lt)
    have hexp_last : Real.exp (-β * ε 0) * q_r ^ L_last = Real.exp (-β * ε d_last) := by
      dsimp only [q_r, L_last]; rw [← Real.exp_nat_mul, ← Real.exp_add, hε d_last]; congr 1; ring
    rw [← hexp_last]; field_simp [h1_ne]
  rw [hrange, htail, ← mul_add]

/-- Closed-form energy-flow reduction `\label{flow}` and `\label{33}` under uniformity `(G)` at
`0 < \beta`. -/
theorem energyFlowA_eq_of_uniform [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {U : H_AB ≃ₗᵢ[ℂ] H_AB}
    (hU : IsUniformThermalProcess ε η l ψAB U) (ρ : Matrix (Fin d) (Fin d) ℂ)
    {β : ℝ} (hβ : 0 < β) :
    energyFlowA ε η ψAB U ρ β =
      (∑ j : Fin d, ∑ j' : Fin d, ε j * (Real.exp (β * ε j') *
          ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
              ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩))
            else 0) +
            ((d : ℝ)⁻¹) * Real.exp (-β * ε ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩))) *
          population ρ j') - ∑ j : Fin d, ε j * population ρ j := by
  rw [energyFlowA_eq_stochasticMatrix hS.strictMono.injective η ψAB hU.isThermalProcess ρ β]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [thermometerStochasticMatrix_eq_of_uniform hS hε ψAB hU hβ j j']

private lemma integrable_tsum_of_nonneg {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} {f : ι → α → ℝ} (hf_int : ∀ i, Integrable (f i) μ)
    (hf_nn : ∀ i x, 0 ≤ f i x) (hsum : Summable fun i ↦ ∫ x, f i x ∂μ)
    (hf_sum : ∀ x, Summable fun i ↦ f i x) :
    Integrable (fun x ↦ ∑' i, f i x) μ := by
  have heq : (fun x ↦ ∑' i, f i x) = fun x ↦ (∑' i, ENNReal.ofReal (f i x)).toReal := by
    ext x; rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hf_nn i x) (hf_sum x),
      ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ hf_nn i x)]
  have hm_i : ∀ i, AEMeasurable (fun x ↦ ENNReal.ofReal (f i x)) μ := fun i ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hf_int i).aemeasurable
  refine ⟨heq ▸ (AEMeasurable.tsum hm_i).ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    ∫⁻ x, ‖∑' i, f i x‖ₑ ∂μ
        ≤ ∫⁻ x, ∑' i, ENNReal.ofReal (f i x) ∂μ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal (tsum_nonneg fun i ↦ hf_nn i x),
            ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hf_nn i x) (hf_sum x)]
    _ < ∞ := by
        rw [lintegral_tsum hm_i]
        have ht : ∀ i, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ = ENNReal.ofReal (∫ x, f i x ∂μ) :=
          fun i ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int i) (.of_forall (hf_nn i))).symm
        simp_rw [ht, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg (hf_nn i)) hsum]
        exact ENNReal.ofReal_lt_top

private lemma integrable_sum_and_integral_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    obtain ⟨hint_s, hint_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert has]
    exact ⟨ha.add hint_s, (integral_add ha hint_s).trans (congrArg (∫ x, f a x ∂μ + ·) hint_eq)⟩

private lemma unitary_entry_norm_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (p q : α) : ‖(U : Matrix α α ℂ) p q‖ ^ 2 ≤ 1 := by
  have hcol := sum_shell_norm_sq_eq U (Pi.single q (1 : ℂ))
  have hrhs : (∑ r : α, ‖(Pi.single q (1 : ℂ) : α → ℂ) r‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single q]; · simp
    · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
    · exact fun hq ↦ (hq (Finset.mem_univ q)).elim
  have hlhs : ∀ p' : α, (∑ r : α, (U : Matrix α α ℂ) p' r * (Pi.single q (1 : ℂ) : α → ℂ) r) =
      (U : Matrix α α ℂ) p' q := fun p' ↦ by
    rw [Finset.sum_eq_single q]; · simp
    · intro r _ hrq; simp [Pi.single_eq_of_ne hrq]
    · exact fun hq ↦ (hq (Finset.mem_univ q)).elim
  simp_rw [hlhs, hrhs] at hcol
  exact hcol ▸ Finset.single_le_sum (f := fun x : α ↦ ‖(U : Matrix α α ℂ) x q‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)

private lemma integrable_and_eq_dft_stochasticMatrix
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (η : ℕ → ℝ) (l : Fin d → ℕ)
    (β : ℝ) (j j' : Fin d) :
    Integrable
      (fun V ↦ thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j')
      (infiniteHaarShellMeasure l m_B) ∧
    (∫ V, thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j'
      ∂infiniteHaarShellMeasure l m_B) =
      thermometerStochasticMatrix ψAB η
        (unitaryOfShellUnitaries ψAB l (fun ℓ ↦ shellDftUnitary (ShellIdx l m_B ℓ))) β j j' := by
  let μ := infiniteHaarShellMeasure l m_B
  let U₀ := unitaryOfShellUnitaries ψAB l (fun ℓ ↦ shellDftUnitary (ShellIdx l m_B ℓ))
  let F : ((ℕ × Fin m_B) × (ℕ × Fin m_B)) →
      (∀ ℓ : ℕ, Matrix.unitaryGroup (ShellIdx l m_B ℓ) ℂ) → ℝ :=
    fun pp' V ↦ bathGibbsWeight m_B η β pp'.2.1 *
      ‖⟪ψAB (j, pp'.1), unitaryOfShellUnitaries ψAB l V (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2
  have hF_nn : ∀ pp' V, 0 ≤ F pp' V := fun pp' _ ↦
    mul_nonneg (bathGibbsWeight_nonneg m_B η β pp'.2.1) (sq_nonneg _)
  have hF_int_exp : ∀ pp', Integrable (F pp') μ ∧ (∫ V, F pp' V ∂μ) =
      bathGibbsWeight m_B η β pp'.2.1 * ‖⟪ψAB (j, pp'.1), U₀ (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 := by
    intro pp'
    by_cases hsh : l j + pp'.1.1 = l j' + pp'.2.1
    · let ℓ := l j + pp'.1.1
      let p_sh : ShellIdx l m_B ℓ := ⟨(j, pp'.1), rfl⟩
      let q_sh : ShellIdx l m_B ℓ := ⟨(j', pp'.2), hsh.symm⟩
      have heq : F pp' = fun V ↦ bathGibbsWeight m_B η β pp'.2.1 *
          ‖(V ℓ : Matrix _ _ ℂ) p_sh q_sh‖ ^ 2 := by
        ext V; change bathGibbsWeight m_B η β pp'.2.1 *
          ‖⟪ψAB p_sh.1, unitaryOfShellUnitaries ψAB l V (ψAB q_sh.1)⟫_ℂ‖ ^ 2 = _
        rw [inner_unitaryOfShellUnitaries_shell]
      have hmeas : Measurable fun V : ∀ k : ℕ, Matrix.unitaryGroup (ShellIdx l m_B k) ℂ ↦
          bathGibbsWeight m_B η β pp'.2.1 * ‖(V ℓ : Matrix _ _ ℂ) p_sh q_sh‖ ^ 2 :=
        (continuous_const.mul
          ((continuous_subtype_val.matrix_elem p_sh q_sh).norm.pow 2)).measurable.comp
          (measurable_pi_apply ℓ)
      refine ⟨heq ▸ Integrable.of_bound hmeas.aestronglyMeasurable
        (bathGibbsWeight m_B η β pp'.2.1) (Filter.Eventually.of_forall fun V ↦ ?_), ?_⟩
      · rw [Real.norm_of_nonneg (mul_nonneg (bathGibbsWeight_nonneg m_B η β pp'.2.1) (sq_nonneg _))]
        exact mul_le_of_le_one_right (bathGibbsWeight_nonneg m_B η β pp'.2.1)
          (unitary_entry_norm_le_one (V ℓ) p_sh q_sh)
      · have hu₀ : ‖⟪ψAB (j, pp'.1), U₀ (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 =
            (shellDegeneracy l m_B ℓ : ℝ)⁻¹ := by
          change ‖⟪ψAB p_sh.1, U₀ (ψAB q_sh.1)⟫_ℂ‖ ^ 2 = _
          rw [inner_unitaryOfShellUnitaries_shell, shellDftUnitary_norm_sq, shellDegeneracy_def]
        rw [heq, integral_const_mul, integral_infiniteHaarShellMeasure_normSq l m_B ℓ p_sh q_sh,
          hu₀]
    · have hzero : F pp' = fun _ ↦ 0 := funext fun V ↦ by
        dsimp only [F]
        rw [inner_unitaryOfShellUnitaries_of_ne ψAB l V (p := (j, pp'.1)) (q := (j', pp'.2)) hsh,
          norm_zero, zero_pow two_ne_zero, mul_zero]
      have hu₀_zero : ‖⟪ψAB (j, pp'.1), U₀ (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 = 0 := by
        rw [inner_unitaryOfShellUnitaries_of_ne ψAB l _ (p := (j, pp'.1)) (q := (j', pp'.2)) hsh,
          norm_zero, zero_pow two_ne_zero]
      rw [hzero, hu₀_zero, mul_zero]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
  have hF_int : ∀ pp', Integrable (F pp') μ := fun pp' ↦ (hF_int_exp pp').1
  have hF_exp : ∀ pp', (∫ V, F pp' V ∂μ) =
      bathGibbsWeight m_B η β pp'.2.1 * ‖⟪ψAB (j, pp'.1), U₀ (ψAB (j', pp'.2))⟫_ℂ‖ ^ 2 :=
    fun pp' ↦ (hF_int_exp pp').2
  have hsum_int : Summable fun pp' ↦ ∫ V, F pp' V ∂μ :=
    (summable_thermometerStochasticMatrix_prod ψAB η U₀ β j j').congr fun pp' ↦ (hF_exp pp').symm
  have hsum_int_norm : Summable fun pp' ↦ ∫ V, ‖F pp' V‖ ∂μ :=
    hsum_int.congr fun pp' ↦ integral_congr_ae (Filter.Eventually.of_forall fun V ↦
      (Real.norm_of_nonneg (hF_nn pp' V)).symm)
  have hG_eq :
      (fun V ↦ thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j') =
      fun V ↦ ∑' pp', F pp' V :=
    funext fun V ↦ thermometerStochasticMatrix_eq_tsum_prod ψAB η _ β j j'
  rw [hG_eq]
  refine ⟨integrable_tsum_of_nonneg hF_int hF_nn hsum_int fun V ↦
      summable_thermometerStochasticMatrix_prod ψAB η _ β j j', ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum_int_norm,
    tsum_congr hF_exp, ← thermometerStochasticMatrix_eq_tsum_prod ψAB η U₀ β j j']

/-- Integrability of each matrix element of `thermometerStochasticMatrix` over the Haar ensemble
`infiniteHaarShellMeasure`. -/
theorem integrable_thermometerStochasticMatrix
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) (η : ℕ → ℝ) (l : Fin d → ℕ)
    (β : ℝ) (j j' : Fin d) :
    Integrable
      (fun V ↦ thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j')
      (infiniteHaarShellMeasure l m_B) := by
  exact (integrable_and_eq_dft_stochasticMatrix ψAB η l β j j').1

/-- Under Haar randomness `(R)`, `IsCommensurateSpectrum`, `m_B > 0`, and `0 < \beta`, the expected
entry of `thermometerStochasticMatrix` over `infiniteHaarShellMeasure` equals the exact closed form
`\label{33}`. -/
theorem integral_infiniteHaarShellMeasure_thermometerStochasticMatrix [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB) {β : ℝ} (hβ : 0 < β) (j j' : Fin d) :
    (∫ V, thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j'
        ∂infiniteHaarShellMeasure l m_B) =
      Real.exp (β * ε j') *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
            ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩))
          else 0) +
          ((d : ℝ)⁻¹) * Real.exp (-β * ε ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩)) := by
  obtain ⟨hN, hη, _⟩ := isCommensurateSpectrum_iff.mp hS
  have hU₀ : IsUniformThermalProcess ε η l ψAB
      (unitaryOfShellUnitaries ψAB l (fun ℓ ↦ shellDftUnitary (ShellIdx l m_B ℓ))) :=
    ⟨isThermalProcess_unitaryOfShellUnitaries hN hη hε ψAB _, fun ℓ p q ↦ by
      rw [inner_unitaryOfShellUnitaries_shell, shellDftUnitary_norm_sq, shellDegeneracy_def]⟩
  rw [(integrable_and_eq_dft_stochasticMatrix ψAB η l β j j').2,
    thermometerStochasticMatrix_eq_of_uniform hS hε ψAB hU₀ hβ j j']

/-- Integrability of the random system energy flow `energyFlowA` over `infiniteHaarShellMeasure`
under `IsCommensurateSpectrum`. -/
theorem integrable_energyFlowA [NeZero d]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (β : ℝ) :
    Integrable (fun V ↦ energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β)
      (infiniteHaarShellMeasure l m_B) := by
  obtain ⟨hN, hη, _⟩ := isCommensurateSpectrum_iff.mp hS
  have heq : (fun V ↦ energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β) =
      fun V ↦ (∑ j : Fin d, ∑ j' : Fin d,
          ε j * thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j' *
            population ρ j') - ∑ j : Fin d, ε j * population ρ j :=
    funext fun V ↦ energyFlowA_eq_stochasticMatrix hS.strictMono.injective η ψAB
      (isThermalProcess_unitaryOfShellUnitaries hN hη hε ψAB V) ρ β
  rw [heq]
  exact (integrable_sum_and_integral_sum Finset.univ fun j _ ↦
    (integrable_sum_and_integral_sum Finset.univ fun j' _ ↦
      ((integrable_thermometerStochasticMatrix ψAB η l β j j').const_mul (ε j)).mul_const
        (population ρ j')).1).1.sub (integrable_const _)

/-- Under Haar randomness `(R)`, `IsCommensurateSpectrum`, `m_B > 0`, and `0 < \beta`, the
expectation of `energyFlowA` over `infiniteHaarShellMeasure` coincides with the closed-form
uniform heat flow `\label{flow}` and `\label{33}`. -/
theorem integral_infiniteHaarShellMeasure_energyFlowA [NeZero d] [NeZero m_B]
    {ε : Fin d → ℝ} {η : ℕ → ℝ} {N : ℕ} (hS : IsCommensurateSpectrum ε η N)
    {l : Fin d → ℕ} (hε : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / N)
    (ψAB : HilbertBasis (Fin d × (ℕ × Fin m_B)) ℂ H_AB)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {β : ℝ} (hβ : 0 < β) :
    (∫ V, energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β
        ∂infiniteHaarShellMeasure l m_B) =
      (∑ j : Fin d, ∑ j' : Fin d, ε j * (Real.exp (β * ε j') *
          ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
              ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩))
            else 0) +
            ((d : ℝ)⁻¹) * Real.exp (-β * ε ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩))) *
          population ρ j') - ∑ j : Fin d, ε j * population ρ j := by
  obtain ⟨hN, hη, _⟩ := isCommensurateSpectrum_iff.mp hS
  have heq : (fun V ↦ energyFlowA ε η ψAB (unitaryOfShellUnitaries ψAB l V) ρ β) =
      fun V ↦ (∑ j : Fin d, ∑ j' : Fin d,
          ε j * thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j' *
            population ρ j') - ∑ j : Fin d, ε j * population ρ j :=
    funext fun V ↦ energyFlowA_eq_stochasticMatrix hS.strictMono.injective η ψAB
      (isThermalProcess_unitaryOfShellUnitaries hN hη hε ψAB V) ρ β
  have hint_inner := fun j : Fin d ↦
    integrable_sum_and_integral_sum (μ := infiniteHaarShellMeasure l m_B) Finset.univ fun j' _ ↦
      ((integrable_thermometerStochasticMatrix ψAB η l β j j').const_mul (ε j)).mul_const
        (population ρ j')
  obtain ⟨hint_outer, heq_outer⟩ :=
    integrable_sum_and_integral_sum Finset.univ fun j _ ↦ (hint_inner j).1
  rw [heq, integral_sub hint_outer (integrable_const _), integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  congr 1; rw [heq_outer]
  refine Finset.sum_congr rfl fun j _ ↦ (hint_inner j).2.trans (Finset.sum_congr rfl fun j' _ ↦ ?_)
  have hassoc : (fun V ↦ ε j *
        thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j' *
          population ρ j') =
      fun V ↦ (ε j * population ρ j') *
        thermometerStochasticMatrix ψAB η (unitaryOfShellUnitaries ψAB l V) β j j' := by
    ext V; ring
  rw [hassoc, integral_const_mul,
    integral_infiniteHaarShellMeasure_thermometerStochasticMatrix hS hε ψAB hβ j j']
  ring

end StochasticMatrix

end Papers.arxiv_2606_31969

end
