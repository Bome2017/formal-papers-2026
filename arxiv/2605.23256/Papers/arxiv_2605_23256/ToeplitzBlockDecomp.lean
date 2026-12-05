module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, Đorđije Vujadinović,
   "Toeplitz operators on pluriharmonic Fock spaces", arXiv:2605.23256,
   https://arxiv.org/abs/2605.23256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23256.ToeplitzSchatten

/-!
# Orthogonal $M \oplus N$ Block Decomposition of Pluriharmonic Toeplitz Operators

Formalization of the orthogonal block splitting $\mathcal{PH}_\alpha^2(\mathbb{C}^n) = M \oplus N$
and the four-block Toeplitz operator decomposition from Subsection 3.3 (`L569–583, 599–603`) of
`Pluriharmonic-Fock-spaces.tex` (`arXiv:2605.23256`):

1. **Projections `holoProj` ($P_M$) and `antiHoloProj` ($P_N$)**: self-adjointness, mutual
   orthogonality, resolution of the identity `holoProj + antiHoloProj = id`, and evaluation on
   `pluriharmonicKernel`.
2. **Blocks `toeplitzHoloBlock` ($T_{M,\mu} = P_M T_\mu$) and `toeplitzAntiHoloBlock`
   ($T_{N,\mu} = P_N T_\mu$)**: weak inner-product identities (`L580–581`), integral kernel
   formulas (`L573`), four-block identity
   `T_μ = T_{M,μ} P_M + T_{M,μ} P_N + T_{N,μ} P_M + T_{N,μ} P_N` (`L599`), and adjoint relation
   `(T_{M,μ} P_N)† = T_{N,μ} P_M` (`L600–603`).
3. **Holomorphic compression and conjugation symmetry**: `holoToeplitzMeasureOp`, exact singular
   value equality `a_m(T_{M,μ} P_M) = a_m(holoToeplitzMeasureOp)`, conjugation bound
   `a_m(T_{N,μ} P_N) ≤ a_m(T_{M,μ} P_M)`, and Schatten reduction
   `memSchatten_toeplitzMeasureOp_of_holo_and_cross`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate InnerProduct

namespace Papers.arxiv_2605_23256

private lemma inner_holoProj_right {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (u v : PluriharmonicFock α n) :
    ⟪u, holoProj α n v⟫_ℂ = ⟪holoProj α n u, holoProj α n v⟫_ℂ := by
  have hzero : ⟪antiHoloProj α n u, holoProj α n v⟫_ℂ = 0 := by
    rw [antiHoloProj_apply_eq, holoProj_apply_eq]
    exact (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).symm.inner_eq
      (mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply u))
      (mem_holoSubmodule_holoToPH (holoPart v))
  conv_lhs => rw [eq_holoToPH_add_antiHoloToPH u, ← holoProj_apply_eq, ← antiHoloProj_apply_eq]
  rw [inner_add_left, hzero, add_zero]

private lemma inner_antiHoloProj_right {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (u v : PluriharmonicFock α n) :
    ⟪u, antiHoloProj α n v⟫_ℂ = ⟪antiHoloProj α n u, antiHoloProj α n v⟫_ℂ := by
  have hzero : ⟪holoProj α n u, antiHoloProj α n v⟫_ℂ = 0 := by
    rw [holoProj_apply_eq, antiHoloProj_apply_eq]
    exact (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).inner_eq
      (mem_holoSubmodule_holoToPH (holoPart u))
      (mem_antiHoloZeroSubmodule_antiHoloToPH (antiHoloPart_zero_apply v))
  conv_lhs => rw [eq_holoToPH_add_antiHoloToPH u, ← holoProj_apply_eq, ← antiHoloProj_apply_eq]
  rw [inner_add_left, hzero, zero_add]

@[simp] theorem adjoint_holoProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (holoProj α n)† = holoProj α n := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_holoProj_right,
    ← inner_conj_symm (holoProj α n u), inner_holoProj_right, inner_conj_symm]

@[simp] theorem adjoint_antiHoloProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    (antiHoloProj α n)† = antiHoloProj α n := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_antiHoloProj_right,
    ← inner_conj_symm (antiHoloProj α n u), inner_antiHoloProj_right, inner_conj_symm]

theorem holoProj_add_antiHoloProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    holoProj α n + antiHoloProj α n = ContinuousLinearMap.id ℂ (PluriharmonicFock α n) := by
  ext f z
  rw [add_apply, ContinuousLinearMap.id_apply, PluriharmonicFock.add_apply,
    holoProj_apply_eq, antiHoloProj_apply_eq, ← PluriharmonicFock.add_apply,
    ← eq_holoToPH_add_antiHoloToPH]

@[simp] theorem holoProj_comp_antiHoloProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    holoProj α n ∘L antiHoloProj α n = 0 :=
  (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).starProjection_comp_starProjection

@[simp] theorem antiHoloProj_comp_holoProj (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    antiHoloProj α n ∘L holoProj α n = 0 :=
  (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).symm.starProjection_comp_starProjection

private lemma holoPart_pluriharmonicKernel {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (z : EuclideanSpace ℂ (Fin n)) :
    holoPart (pluriharmonicKernel α n z) = fockKernel α n z ∧
      antiHoloPart (pluriharmonicKernel α n z) = fockKernel α n z - fockKernel α n 0 :=
  holoPart_eq_of_decomp (by simp) fun w ↦ by
    simp only [pluriharmonicKernel_apply, map_sub, HolomorphicFock.sub_apply,
      fockKernel_apply, inner_zero_left, zero_div, Complex.exp_zero, map_one,
      ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, inner_conj_symm]
    ring

@[simp] theorem holoProj_pluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    holoProj α n (pluriharmonicKernel α n z) = holoToPH α n (fockKernel α n z) := by
  rw [holoProj_apply_eq, (holoPart_pluriharmonicKernel z).1]

@[simp] theorem antiHoloProj_pluriharmonicKernel (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    antiHoloProj α n (pluriharmonicKernel α n z) =
      antiHoloToPH α n (fockKernel α n z - fockKernel α n 0) := by
  rw [antiHoloProj_apply_eq, (holoPart_pluriharmonicKernel z).2]

/-- Holomorphic block `T_{M,μ} := P_M ∘ T_μ` (`L573–580`). -/
@[expose] def toeplitzHoloBlock (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
  holoProj α n ∘L toeplitzMeasureOp α n μ hμ

theorem toeplitzHoloBlock_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    toeplitzHoloBlock α n μ hμ = holoProj α n ∘L toeplitzMeasureOp α n μ hμ := rfl

/-- Anti-holomorphic block `T_{N,μ} := P_N ∘ T_μ` (`L573–581`). -/
@[expose] def toeplitzAntiHoloBlock (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
  antiHoloProj α n ∘L toeplitzMeasureOp α n μ hμ

theorem toeplitzAntiHoloBlock_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    toeplitzAntiHoloBlock α n μ hμ = antiHoloProj α n ∘L toeplitzMeasureOp α n μ hμ := rfl

theorem inner_toeplitzHoloBlock {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : PluriharmonicFock α n) :
    ⟪g, toeplitzHoloBlock α n μ hμ f⟫_ℂ =
      ∫ w, conj (holoProj α n g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [toeplitzHoloBlock_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_holoProj, inner_toeplitzMeasureOp]

theorem inner_toeplitzHoloBlock_left {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f g : PluriharmonicFock α n) :
    ⟪toeplitzHoloBlock α n μ hμ f, g⟫_ℂ =
      ∫ w, conj (f w) * holoProj α n g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [← inner_conj_symm (toeplitzHoloBlock α n μ hμ f) g, inner_toeplitzHoloBlock, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

theorem inner_toeplitzAntiHoloBlock {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : PluriharmonicFock α n) :
    ⟪g, toeplitzAntiHoloBlock α n μ hμ f⟫_ℂ =
      ∫ w, conj (antiHoloProj α n g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [toeplitzAntiHoloBlock_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_antiHoloProj, inner_toeplitzMeasureOp]

theorem inner_toeplitzAntiHoloBlock_left {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f g : PluriharmonicFock α n) :
    ⟪toeplitzAntiHoloBlock α n μ hμ f, g⟫_ℂ =
      ∫ w, conj (f w) * antiHoloProj α n g w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [← inner_conj_symm (toeplitzAntiHoloBlock α n μ hμ f) g, inner_toeplitzAntiHoloBlock,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

/-- Integral kernel representation of `toeplitzHoloBlock` (`L573`). -/
theorem toeplitzHoloBlock_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzHoloBlock α n μ hμ f z =
      ∫ w, f w * Complex.exp (⟪w, z⟫_ℂ / (α : ℂ)) * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [← inner_pluriharmonicKernel_left z (toeplitzHoloBlock α n μ hμ f),
    inner_toeplitzHoloBlock]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [holoProj_pluriharmonicKernel, holoToPH_apply, fockKernel_apply,
    ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Integral kernel representation of `toeplitzAntiHoloBlock` (`L573`). -/
theorem toeplitzAntiHoloBlock_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (f : PluriharmonicFock α n) (z : EuclideanSpace ℂ (Fin n)) :
    toeplitzAntiHoloBlock α n μ hμ f z =
      ∫ w, f w * (Complex.exp (⟪z, w⟫_ℂ / (α : ℂ)) - 1) *
        ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [← inner_pluriharmonicKernel_left z (toeplitzAntiHoloBlock α n μ hμ f),
    inner_toeplitzAntiHoloBlock]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [antiHoloProj_pluriharmonicKernel, antiHoloToPH_apply, Complex.conj_conj,
    HolomorphicFock.sub_apply, fockKernel_apply, fockKernel_apply, inner_zero_left, zero_div,
    Complex.exp_zero]
  ring

theorem toeplitzMeasureOp_eq_holoBlock_add_antiHoloBlock (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    toeplitzMeasureOp α n μ hμ = toeplitzHoloBlock α n μ hμ + toeplitzAntiHoloBlock α n μ hμ := by
  rw [toeplitzHoloBlock_def, toeplitzAntiHoloBlock_def, ← ContinuousLinearMap.add_comp,
    holoProj_add_antiHoloProj, ContinuousLinearMap.id_comp]

/-- Four-block splitting `T_μ = T_{M,μ} P_M + T_{M,μ} P_N + T_{N,μ} P_M + T_{N,μ} P_N`
(`L599`). -/
theorem toeplitzMeasureOp_eq_four_blocks (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    toeplitzMeasureOp α n μ hμ =
      toeplitzHoloBlock α n μ hμ ∘L holoProj α n +
      toeplitzHoloBlock α n μ hμ ∘L antiHoloProj α n +
      toeplitzAntiHoloBlock α n μ hμ ∘L holoProj α n +
      toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n := by
  calc toeplitzMeasureOp α n μ hμ
      = (toeplitzHoloBlock α n μ hμ + toeplitzAntiHoloBlock α n μ hμ) ∘L
          (holoProj α n + antiHoloProj α n) := by
          rw [← toeplitzMeasureOp_eq_holoBlock_add_antiHoloBlock, holoProj_add_antiHoloProj,
            ContinuousLinearMap.comp_id]
    _ = _ := by
          rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
            ContinuousLinearMap.comp_add]
          abel

/-- Adjoint identity `(T_{M,μ} P_N)† = T_{N,μ} P_M` (`L600–603`). -/
theorem adjoint_toeplitzHoloBlock_comp_antiHoloProj (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (toeplitzHoloBlock α n μ hμ ∘L antiHoloProj α n)† =
      toeplitzAntiHoloBlock α n μ hμ ∘L holoProj α n := by
  rw [toeplitzHoloBlock_def, toeplitzAntiHoloBlock_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_antiHoloProj, adjoint_holoProj,
    (toeplitzMeasureOp_isSelfAdjoint μ hμ).adjoint_eq, ← ContinuousLinearMap.comp_assoc]

/-- Compression `J† ∘L T_μ ∘L J` of `T_μ` to the holomorphic Fock space `HolomorphicFock α n`. -/
@[expose] def holoToeplitzMeasureOp (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    HolomorphicFock α n →L[ℂ] HolomorphicFock α n :=
  (holoToPH α n).toContinuousLinearMap† ∘L toeplitzMeasureOp α n μ hμ ∘L
    (holoToPH α n).toContinuousLinearMap

theorem holoToeplitzMeasureOp_def (α : ℝ) [Fact (0 < α)] (n : ℕ)
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    holoToeplitzMeasureOp α n μ hμ =
      (holoToPH α n).toContinuousLinearMap† ∘L toeplitzMeasureOp α n μ hμ ∘L
        (holoToPH α n).toContinuousLinearMap := rfl

private lemma adjoint_holoToPH_apply {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    ((holoToPH α n).toContinuousLinearMap†) f = holoPart f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪holoToPH α n g, f⟫_ℂ = ⟪g, holoPart f⟫_ℂ
  conv_lhs => rw [eq_holoToPH_add_antiHoloToPH f]
  rw [inner_add_right, (holoSubmodule_orthogonal_antiHoloZeroSubmodule α n).inner_eq
    (mem_holoSubmodule_holoToPH g) (mem_antiHoloZeroSubmodule_antiHoloToPH
      (antiHoloPart_zero_apply f)), add_zero, (holoToPH α n).inner_map_map]

private lemma holoToPH_comp_adjoint {α : ℝ} [Fact (0 < α)] {n : ℕ} :
    (holoToPH α n).toContinuousLinearMap ∘L (holoToPH α n).toContinuousLinearMap† =
      holoProj α n := by
  ext f z
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    adjoint_holoToPH_apply, holoProj_apply_eq]

private lemma adjoint_holoToPH_comp {α : ℝ} [Fact (0 < α)] {n : ℕ} :
    (holoToPH α n).toContinuousLinearMap† ∘L (holoToPH α n).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (HolomorphicFock α n) := by
  ext g z
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    adjoint_holoToPH_apply, ContinuousLinearMap.id_apply]
  have hdec : ∀ w, holoToPH α n g w = g w + conj ((0 : HolomorphicFock α n) w) := fun w ↦ by
    simp
  rw [(holoPart_eq_of_decomp (f := holoToPH α n g) (g := g) (h := 0) (by simp) hdec).1]

theorem inner_holoToeplitzMeasureOp {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (g f : HolomorphicFock α n) :
    ⟪g, holoToeplitzMeasureOp α n μ hμ f⟫_ℂ =
      ∫ w, conj (g w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ := by
  rw [holoToeplitzMeasureOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_toeplitzMeasureOp]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [LinearIsometry.coe_toContinuousLinearMap, holoToPH_apply, holoToPH_apply]

theorem holoToeplitzMeasureOp_isPositive {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) :
    (holoToeplitzMeasureOp α n μ hμ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  have heq : ⟪holoToeplitzMeasureOp α n μ hμ f, f⟫_ℂ =
      ((∫ w, ‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) ∂μ : ℝ) : ℂ) := by
    rw [← inner_conj_symm _ f, inner_holoToeplitzMeasureOp, ← integral_complex_ofReal]
    have hconj : (∫ w, conj (f w) * f w * ((Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ) =
        ∫ w, ((‖f w‖ ^ 2 * Real.exp (-‖w‖ ^ 2 / α) : ℝ) : ℂ) ∂μ :=
      integral_congr_ae (ae_of_all _ fun w ↦ by
        dsimp only; rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul])
    rw [hconj, integral_complex_ofReal, Complex.conj_ofReal]
  rw [heq, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ ↦ by positivity⟩

/-- Exact singular-value equality between `T_{M,μ} P_M` and `holoToeplitzMeasureOp` (`L599`). -/
theorem singularValue_toeplitzHoloBlock_comp_holoProj {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) (m : ℕ) :
    (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).singularValue m =
      (holoToeplitzMeasureOp α n μ hμ).singularValue m := by
  let J := (holoToPH α n).toContinuousLinearMap
  have hJ : ‖J‖₊ ≤ 1 := NNReal.coe_le_coe.mp (holoToPH α n).norm_toContinuousLinearMap_le
  have hJadj : ‖J†‖₊ ≤ 1 := by simpa only [LinearIsometryEquiv.nnNorm_map] using hJ
  have h1 : toeplitzHoloBlock α n μ hμ ∘L holoProj α n =
      J ∘L holoToeplitzMeasureOp α n μ hμ ∘L J† := by
    rw [toeplitzHoloBlock_def, holoToeplitzMeasureOp_def, ← holoToPH_comp_adjoint]
    simp only [ContinuousLinearMap.comp_assoc, J]
  have h2 : holoToeplitzMeasureOp α n μ hμ =
      J† ∘L (toeplitzHoloBlock α n μ hμ ∘L holoProj α n) ∘L J := by
    rw [h1]
    simp only [← ContinuousLinearMap.comp_assoc]
    rw [adjoint_holoToPH_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc,
      adjoint_holoToPH_comp, ContinuousLinearMap.comp_id]
  refine le_antisymm ?_ ?_
  · rw [h1]
    calc (J ∘L holoToeplitzMeasureOp α n μ hμ ∘L J†).singularValue m
        ≤ ‖J‖₊ * (holoToeplitzMeasureOp α n μ hμ).singularValue m * ‖J†‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le _ _ _ m
      _ ≤ 1 * (holoToeplitzMeasureOp α n μ hμ).singularValue m * 1 := by gcongr
      _ = (holoToeplitzMeasureOp α n μ hμ).singularValue m := by simp
  · rw [h2]
    calc (J† ∘L (toeplitzHoloBlock α n μ hμ ∘L holoProj α n) ∘L J).singularValue m
        ≤ ‖J†‖₊ * (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).singularValue m * ‖J‖₊ :=
          ContinuousLinearMap.singularValue_comp_comp_le _ _ _ m
      _ ≤ 1 * (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).singularValue m * 1 := by gcongr
      _ = (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).singularValue m := by simp

private def conjIso (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    PluriharmonicFock α n →ₛₗᵢ[starRingEnd ℂ] PluriharmonicFock α n where
  toFun f := PluriharmonicFock.ofPluriharmonic f.isPluriharmonic.conj (by
    have hmeq : eLpNorm (fun z ↦ conj (f z)) 2 (gaussianMeasure α 2 n) =
        eLpNorm (f : EuclideanSpace ℂ (Fin n) → ℂ) 2 (gaussianMeasure α 2 n) :=
      eLpNorm_congr_norm_ae (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable
        f.continuous.aestronglyMeasurable (ae_of_all _ fun z ↦ Complex.norm_conj (f z))
    rw [MemLp, hmeq]; exact f.memLp.eLpNorm_lt_top)
  map_add' f₁ f₂ := by ext z; simp [PluriharmonicFock.ofPluriharmonic_apply]
  map_smul' c f := by ext z; simp [PluriharmonicFock.ofPluriharmonic_apply]
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PluriharmonicFock.norm_sq_eq_integral, PluriharmonicFock.norm_sq_eq_integral]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [PluriharmonicFock.ofPluriharmonic_apply])

private lemma conjIso_apply {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n)
    (z : EuclideanSpace ℂ (Fin n)) : conjIso α n f z = conj (f z) :=
  PluriharmonicFock.ofPluriharmonic_apply f.isPluriharmonic.conj _ z

private lemma conjIso_conjIso {α : ℝ} [Fact (0 < α)] {n : ℕ} (f : PluriharmonicFock α n) :
    conjIso α n (conjIso α n f) = f := by
  ext z; simp [conjIso_apply]

private lemma inner_conjIso {α : ℝ} [Fact (0 < α)] {n : ℕ} (f g : PluriharmonicFock α n) :
    ⟪conjIso α n f, conjIso α n g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  rw [PluriharmonicFock.inner_eq_integral, PluriharmonicFock.inner_eq_integral, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp [conjIso_apply, map_mul]

private lemma holoProj_conjIso_antiHoloProj {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (v : PluriharmonicFock α n) :
    holoProj α n (conjIso α n (antiHoloProj α n v)) = conjIso α n (antiHoloProj α n v) := by
  have hdec := holoPart_eq_of_decomp (f := conjIso α n (antiHoloProj α n v))
    (g := antiHoloPart v) (h := 0) (by simp) fun w ↦ by
    simp [conjIso_apply, antiHoloProj_apply_eq, antiHoloToPH_apply]
  rw [holoProj_apply_eq, hdec.1]
  ext w
  simp [holoToPH_apply, conjIso_apply, antiHoloProj_apply_eq, antiHoloToPH_apply]

private lemma toeplitzAntiHoloBlock_comp_antiHoloProj_apply {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (v : PluriharmonicFock α n) :
    (toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n) v =
      antiHoloProj α n (conjIso α n
        ((toeplitzHoloBlock α n μ hμ ∘L holoProj α n) (conjIso α n (antiHoloProj α n v)))) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, inner_toeplitzAntiHoloBlock,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_antiHoloProj,
    ← conjIso_conjIso (antiHoloProj α n u), inner_conjIso, ContinuousLinearMap.comp_apply,
    inner_toeplitzHoloBlock, holoProj_conjIso_antiHoloProj, holoProj_conjIso_antiHoloProj,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, conjIso_apply]

/-- Singular-value bound `a_m(T_{N,μ} P_N) ≤ a_m(T_{M,μ} P_M)` (`L599`). -/
theorem singularValue_toeplitzAntiHoloBlock_comp_antiHoloProj_le {α : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ) (m : ℕ) :
    (toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n).singularValue m ≤
      (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).singularValue m := by
  rw [ContinuousLinearMap.le_singularValue_iff]
  intro R hR
  let conjCLM : (PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) →
      (PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n) := fun S ↦
    { toLinearMap :=
        { toFun := fun v ↦ conjIso α n (S (conjIso α n v))
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp [map_smulₛₗ] }
      cont := (conjIso α n).continuous.comp (S.continuous.comp (conjIso α n).continuous) }
  let R' : PluriharmonicFock α n →L[ℂ] PluriharmonicFock α n :=
    antiHoloProj α n ∘L conjCLM R ∘L antiHoloProj α n
  have hR'_rank : R'.rank ≤ m := by
    let S := conjCLM R
    have hS_rank : S.rank ≤ (m : Cardinal) := by
      let f_emb : LinearMap.range (S : PluriharmonicFock α n →ₗ[ℂ] PluriharmonicFock α n) →+
          LinearMap.range (R : PluriharmonicFock α n →ₗ[ℂ] PluriharmonicFock α n) :=
        { toFun := fun y ↦ ⟨conjIso α n y.1, by
            obtain ⟨x, hx⟩ := y.2
            exact ⟨conjIso α n x, by
              change R (conjIso α n x) = conjIso α n y.1
              rw [← hx]; dsimp [S, conjCLM]; rw [conjIso_conjIso]⟩⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b ↦ Subtype.ext (map_add (conjIso α n) a.1 b.1) }
      have hf_inj : Function.Injective f_emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext ((conjIso α n).injective (congrArg Subtype.val h))
      have hcard := rank_le_of_injective_injectiveₛ (starRingEnd ℂ) f_emb
        (starRingEnd ℂ).injective hf_inj fun c y ↦
          Subtype.ext (by simp [f_emb, map_smulₛₗ])
      exact hcard.trans hR
    have hle1 : R'.rank ≤ S.rank :=
      ((S.toLinearMap.comp (antiHoloProj α n).toLinearMap).rank_comp_le_right
        (antiHoloProj α n).toLinearMap).trans
        ((antiHoloProj α n).toLinearMap.rank_comp_le_left S.toLinearMap)
    exact hle1.trans hS_rank
  refine (ContinuousLinearMap.singularValue_le_nnnorm_sub _ hR'_rank).trans ?_
  rw [← NNReal.coe_le_coe]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hdiff : ((toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n) - R') v =
      antiHoloProj α n (conjIso α n
        (((toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R)
          (conjIso α n (antiHoloProj α n v)))) := by
    rw [sub_apply, toeplitzAntiHoloBlock_comp_antiHoloProj_apply]
    simp only [R', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, conjCLM, sub_apply, map_sub]
  rw [hdiff]
  have hproj : ∀ w : PluriharmonicFock α n, ‖antiHoloProj α n w‖ ≤ ‖w‖ := fun w ↦ by
    rw [antiHoloProj_apply_eq, (antiHoloToPH α n).norm_map]
    exact norm_antiHoloPart_le w
  calc ‖antiHoloProj α n (conjIso α n
          (((toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R)
            (conjIso α n (antiHoloProj α n v))))‖
      ≤ ‖conjIso α n
          (((toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R)
            (conjIso α n (antiHoloProj α n v)))‖ := hproj _
    _ = ‖((toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R)
          (conjIso α n (antiHoloProj α n v))‖ := (conjIso α n).norm_map _
    _ ≤ ‖(toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R‖ *
          ‖conjIso α n (antiHoloProj α n v)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖(toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R‖ * ‖antiHoloProj α n v‖ := by
        rw [(conjIso α n).norm_map]
    _ ≤ ‖(toeplitzHoloBlock α n μ hμ ∘L holoProj α n) - R‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (hproj v) (norm_nonneg _)

theorem memSchatten_toeplitzAntiHoloBlock_comp_antiHoloProj {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (hM : (holoToeplitzMeasureOp α n μ hμ).MemSchatten p) :
    (toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n).MemSchatten p := by
  have hp0 : 0 < p := hM.pos
  have hTM : (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).MemSchatten p := by
    rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top] at hM ⊢
    simpa only [singularValue_toeplitzHoloBlock_comp_holoProj] using hM
  rw [ContinuousLinearMap.memSchatten_iff]
  refine ⟨hp0, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hTM.summable⟩
  exact Real.rpow_le_rpow (NNReal.coe_nonneg _)
    (singularValue_toeplitzAntiHoloBlock_comp_antiHoloProj_le μ hμ m) hp0.le

/-- Reduction of `T_μ ∈ S_p` to the diagonal holomorphic block and the off-diagonal cross block
`T_{M,μ} P_N` (`L599–603`). -/
theorem memSchatten_toeplitzMeasureOp_of_holo_and_cross {α p : ℝ} [Fact (0 < α)] {n : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin n))) (hμ : IsCarlesonMeasure α 2 n μ)
    (hholo : (holoToeplitzMeasureOp α n μ hμ).MemSchatten p)
    (hcross : (toeplitzHoloBlock α n μ hμ ∘L antiHoloProj α n).MemSchatten p) :
    (toeplitzMeasureOp α n μ hμ).MemSchatten p := by
  have hTM : (toeplitzHoloBlock α n μ hμ ∘L holoProj α n).MemSchatten p := by
    rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top] at hholo ⊢
    simpa only [singularValue_toeplitzHoloBlock_comp_holoProj] using hholo
  have hTN : (toeplitzAntiHoloBlock α n μ hμ ∘L antiHoloProj α n).MemSchatten p :=
    memSchatten_toeplitzAntiHoloBlock_comp_antiHoloProj μ hμ hholo
  have hcross' : (toeplitzAntiHoloBlock α n μ hμ ∘L holoProj α n).MemSchatten p := by
    rw [← adjoint_toeplitzHoloBlock_comp_antiHoloProj, ContinuousLinearMap.memSchatten_adjoint_iff]
    exact hcross
  rw [toeplitzMeasureOp_eq_four_blocks]
  exact ((hTM.add hcross).add hcross').add hTN

end Papers.arxiv_2605_23256
