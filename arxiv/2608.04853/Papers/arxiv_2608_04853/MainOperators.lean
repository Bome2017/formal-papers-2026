module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2608_04853.MinimalNormExtension
public import Papers.arxiv_2608_04853.OperatorInterpolation
public import Papers.arxiv_2608_04853.SubgroupFourierInstances

/-!
# Bounded `L²` and Interpolation Extensions of the Minimal-Norm Extension Operator

This module proves Theorem 3.1 (`\label{Theorem:MainResult}`, `results.tex` lines 25–56,
`proofs.tex` lines 5–116) from Daniel Winkle, *"Minimal-Norm Extensions of Stationary Kernels on
Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning"* (`arXiv:2608.04853v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Spectral extension ratio (`spectralExtensionRatio`)**: defines
   `A(ξ_H) := (∫_{H⊥} |k̂(ξ_H + ξ⊥)|² dξ⊥) / |k̂_H(ξ_H)|²` (vanishing when `k̂_H(ξ_H) = 0`),
   and establishes strong measurability, nonnegativity, coset-representative invariance, and a.e.
   inversion symmetry `A(ξ_H⁻¹) = A(ξ_H)`.
2. **Bounded `L²(H) → L²(G)` minimal-norm extension (`l2MinimalNormExtOp`)**: when
   `A ∈ L^∞(Ĝ / H⊥)`, constructs `M : L²(H) →L[ℝ] L²(G)` via the Fourier multiplier
   `ξ ↦ ĝ(ξ + H⊥) k̂(ξ) / k̂_H(ξ + H⊥)`, proves `(M_W g).toLp = M g.toLp` for all `g ∈ 𝒩(H)`,
   uniqueness of bounded extensions when `𝒩(H)` is dense in `L²(H)`, and the Plancherel energy
   identity `‖M g‖² = ∫ A(ξ_H) |ĝ(ξ_H)|² dξ_H`.
3. **Exact operator norm and lower bound (`opNorm_sq_l2MinimalNormExtOp`,
   `inf_norm_sq_l2MinimalNormExtOp`)**: proves `‖M‖² = essSup A` and
   `inf_{‖g‖=1} ‖M g‖² = essInf A` using inversion-symmetrized finite-measure level sets, together
   with the two-sided isomorphism / quasi-best approximation inequalities (`results.tex` lines
   14–22).
4. **Interpolation restriction (`interpMinimalNormExtOp`)**: for `θ ∈ [0, 1]`, restricts `M` to
   `M_θ : 𝒩(H)_θ →L[ℝ] 𝒩(G)_θ` with `‖M_θ‖ ≤ (essSup A) ^ (θ / 2)`.
5. **Pure-LCA formulation (`main_result_lca`)**: instantiates `canonicalSubgroupFourierDuality` so
   Theorem 3.1 applies directly to any σ-compact LCA group `G` with σ-compact Pontryagin dual,
   closed subgroup `H ≤ G`, and regular additive Haar measures `(μG, μH)`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

/-! ### 1. Essential Supremum and Infimum Helpers for Nonnegative `L^∞` Multipliers -/

section EssSupHelpers

private lemma neZero_of_isHaarMeasure {D : Type*} [Group D] [TopologicalSpace D]
    [MeasurableSpace D] (μ : Measure D) [μ.IsHaarMeasure] : NeZero μ :=
  ⟨fun h0 ↦ by
    have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨1, trivial⟩
    simp [h0] at hpos⟩

private lemma ae_le_toReal_eLpNorm_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    ∀ᵐ x ∂μ, A x ≤ (eLpNorm A ⊤ μ).toReal := by
  have hfin : eLpNorm A ⊤ μ ≠ ⊤ := hA.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := A) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hA.aestronglyMeasurable] at hx
  have h1 : ENNReal.ofReal (A x) ≤ eLpNorm A ⊤ μ := by
    rwa [← Real.eNorm_of_nonneg (hnn x)]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1

private lemma isBoundedUnder_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    IsBoundedUnder (· ≤ ·) (ae μ) A :=
  ⟨(eLpNorm A ⊤ μ).toReal, eventually_map.mpr (ae_le_toReal_eLpNorm_top hnn hA)⟩

private lemma isCoboundedUnder_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) :
    IsCoboundedUnder (· ≤ ·) (ae μ) A :=
  ⟨0, fun c hc ↦ by
    rw [eventually_map] at hc
    have hne : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
    obtain ⟨x, hx⟩ := hc.exists
    exact (hnn x).trans hx⟩

private lemma isBoundedUnder_ge_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) :
    IsBoundedUnder (· ≥ ·) (ae μ) A :=
  ⟨0, eventually_map.mpr (.of_forall hnn)⟩

private lemma isCoboundedUnder_ge_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) A :=
  ⟨(eLpNorm A ⊤ μ).toReal, fun c hc ↦ by
    rw [eventually_map] at hc
    have hne : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
    obtain ⟨x, hx1, hx2⟩ := (hc.and (ae_le_toReal_eLpNorm_top hnn hA)).exists
    exact hx1.trans hx2⟩

theorem toReal_eLpNorm_top_eq_essSup {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    (eLpNorm A ⊤ μ).toReal = essSup A μ := by
  have hcob := isCoboundedUnder_le_of_nonneg (μ := μ) hnn
  have hbdd := isBoundedUnder_le_of_memLp_top hnn hA
  have h1 : essSup A μ ≤ (eLpNorm A ⊤ μ).toReal :=
    essSup_le_of_ae_le _ (ae_le_toReal_eLpNorm_top hnn hA) hcob
  have hS_nn : 0 ≤ essSup A μ :=
    le_trans (by simp [essSup_const'])
      (essSup_mono_ae (.of_forall hnn) (isCoboundedUnder_le_of_nonneg fun _ ↦ le_rfl) hbdd)
  have h2 : eLpNorm A ⊤ μ ≤ ENNReal.ofReal (essSup A μ) := by
    rw [eLpNorm_exponent_top hA.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_nnNorm_bound ?_
    filter_upwards [ae_le_essSup hbdd] with x hx
    rw [ ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (hnn x),
      Real.coe_toNNReal _ hS_nn]
    exact hx
  exact le_antisymm
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq (ENNReal.toReal_ofReal hS_nn)) h1

theorem essSup_nonneg_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    0 ≤ essSup A μ := by
  rw [← toReal_eLpNorm_top_eq_essSup hnn hA]
  exact ENNReal.toReal_nonneg

theorem essInf_nonneg_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    0 ≤ essInf A μ :=
  le_essInf_of_ae_le 0 (.of_forall hnn) (isCoboundedUnder_ge_of_memLp_top hnn hA)

theorem essInf_le_essSup_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {A : α → ℝ} (hnn : ∀ x, 0 ≤ A x) (hA : MemLp A ⊤ μ) :
    essInf A μ ≤ essSup A μ := by
  have hne : (ae μ).NeBot := ae_neBot.mpr (NeZero.ne μ)
  have h1 := ae_essInf_le (isBoundedUnder_ge_of_nonneg (μ := μ) hnn)
  have h2 := ae_le_essSup (isBoundedUnder_le_of_memLp_top hnn hA)
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  exact hx1.trans hx2

/-- Given an inversion-invariant σ-finite measure `μ` on a topological group `D` and a measurable
set `E` that is symmetric under inversion (`x⁻¹ ∈ E ↔ x ∈ E`) and has positive measure `μ E ≠ 0`,
there exists a measurable symmetric subset `F ⊆ E` with `0 < μ F < ⊤`. -/
private lemma exists_symm_measurableSet_pos_lt_top {D : Type*} [Group D] [TopologicalSpace D]
    [ContinuousInv D] [MeasurableSpace D] [BorelSpace D] (μ : Measure D)
    [SigmaFinite μ] [μ.IsInvInvariant]
    {E : Set D} (hEm : MeasurableSet E) (hEsym : ∀ x, x⁻¹ ∈ E ↔ x ∈ E) (hEpos : μ E ≠ 0) :
    ∃ F : Set D, MeasurableSet F ∧ F ⊆ E ∧ (∀ x, x⁻¹ ∈ F ↔ x ∈ F) ∧ 0 < μ F ∧ μ F < ⊤ := by
  let B : ℕ → Set D := spanningSets μ
  let Dset : ℕ → Set D := fun n ↦ B n ∪ Inv.inv ⁻¹' B n
  have hDm (n : ℕ) : MeasurableSet (Dset n) :=
    (measurableSet_spanningSets μ n).union
      ((measurableSet_spanningSets μ n).preimage continuous_inv.measurable)
  have hDfin (n : ℕ) : μ (Dset n) < ⊤ := by
    have hpre : μ (Inv.inv ⁻¹' B n) = μ (B n) :=
      (Measure.measurePreserving_inv μ).measure_preimage
        (measurableSet_spanningSets μ n).nullMeasurableSet
    calc μ (Dset n) ≤ μ (B n) + μ (Inv.inv ⁻¹' B n) := measure_union_le _ _
      _ = μ (B n) + μ (B n) := by rw [hpre]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_spanningSets_lt_top μ n,
        measure_spanningSets_lt_top μ n⟩
  have hDsym (n : ℕ) (x : D) : x⁻¹ ∈ Dset n ↔ x ∈ Dset n := by
    simp only [Dset, Set.mem_union, Set.mem_preimage, inv_inv, or_comm]
  have hcov : E = ⋃ n, E ∩ Dset n := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hx, _⟩ ↦ hx⟩
    have huniv : x ∈ ⋃ n, B n := by rw [iUnion_spanningSets]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp huniv
    exact ⟨n, hx, Or.inl hn⟩
  have hex : ∃ n, μ (E ∩ Dset n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hEpos
    rw [hcov]
    exact measure_iUnion_null hall
  obtain ⟨n, hn⟩ := hex
  refine ⟨E ∩ Dset n, hEm.inter (hDm n), Set.inter_subset_left,
    fun x ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨(hEsym x).mp h1, (hDsym n x).mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hEsym x).mpr h1, (hDsym n x).mpr h2⟩⟩,
    pos_iff_ne_zero.mpr hn, (measure_mono Set.inter_subset_right).trans_lt (hDfin n)⟩

end EssSupHelpers

/-! ### 2. Spectral Extension Ratio `spectralExtensionRatio` (`A(ξ_H)`) -/

private lemma coset_mk_out_mul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {H : AddSubgroup G}
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)
    (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
    QuotientGroup.mk (ξH.out * ξPerp.1) = ξH := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr ξPerp.2, mul_one,
    QuotientGroup.out_eq']

section MainResult

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]

/-- Spectral extension ratio `A : Ĝ / H⊥ → ℝ` defined in Theorem 3.1 (`results.tex` lines 33–44):
`A(ξ_H) := (∫_{H⊥} |k̂(ξ_H + ξ⊥)|² dξ⊥) / |k̂_H(ξ_H)|²`, interpreted as `0` whenever
`k̂_H(ξ_H) = 0`. -/
def spectralExtensionRatio (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) : ℝ :=
  (∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
    kHat (ξH.out * ξPerp.1) ^ 2 ∂sys.μPerp) /
    restrictedSpectralDensity sys kHat ξH ^ 2

theorem spectralExtensionRatio_def (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    spectralExtensionRatio sys kHat ξH =
      (∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        kHat (ξH.out * ξPerp.1) ^ 2 ∂sys.μPerp) /
        restrictedSpectralDensity sys kHat ξH ^ 2 := by
  delta spectralExtensionRatio
  rfl

theorem spectralExtensionRatio_of_restrictedSpectralDensity_eq_zero
    (sys : SubgroupFourierDuality G H) (kHat : PontryaginDual (Multiplicative G) → ℝ)
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (h0 : restrictedSpectralDensity sys kHat ξH = 0) :
    spectralExtensionRatio sys kHat ξH = 0 := by
  simp [spectralExtensionRatio_def, h0]

theorem nonneg_spectralExtensionRatio (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) :
    0 ≤ spectralExtensionRatio sys kHat ξH :=
  div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Coset-representative invariance of `spectralExtensionRatio`: for any `ξ ∈ Ĝ` with
`QuotientGroup.mk ξ = ξH`, the numerator integral may be evaluated around `ξ`. -/
theorem spectralExtensionRatio_coset_eq (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    {ξ : PontryaginDual (Multiplicative G)}
    {ξH : PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup}
    (hξ : QuotientGroup.mk ξ = ξH) :
    spectralExtensionRatio sys kHat ξH =
      (∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        kHat (ξ * ξPerp.1) ^ 2 ∂sys.μPerp) /
        restrictedSpectralDensity sys kHat ξH ^ 2 := by
  let _ := sys.instHaarPerp
  have hmem : ξ⁻¹ * ξH.out ∈ PontryaginDual.dualAnnihilator H.toSubgroup :=
    (QuotientGroup.eq.mp (hξ.trans (QuotientGroup.out_eq' ξH).symm))
  let η₀ : PontryaginDual.dualAnnihilator H.toSubgroup := ⟨ξ⁻¹ * ξH.out, hmem⟩
  have hnum : (∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
      kHat (ξH.out * ξPerp.1) ^ 2 ∂sys.μPerp) =
      ∫ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        kHat (ξ * ξPerp.1) ^ 2 ∂sys.μPerp := by
    rw [← integral_mul_left_eq_self
      (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦ kHat (ξ * ξPerp.1) ^ 2) η₀]
    refine integral_congr_ae (.of_forall fun ξPerp ↦ ?_)
    dsimp only
    have hmul : ξ * (η₀ * ξPerp).1 = ξH.out * ξPerp.1 := by
      change ξ * ((ξ⁻¹ * ξH.out) * ξPerp.1) = ξH.out * ξPerp.1
      rw [← mul_assoc, mul_inv_cancel_left]
    rw [hmul]
  rw [spectralExtensionRatio_def, hnum]

private lemma integrable_kHat_sq (sys : SubgroupFourierDuality G H) {k : G → G → ℝ}
    {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat) :
    Integrable (fun ξ ↦ kHat ξ ^ 2) sys.systemG.μDual := by
  obtain ⟨C, _, hC⟩ := hk.exists_ae_le
  refine (hk.integrable_kHat.const_mul C).mono'
    (hk.integrable_kHat.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hC, hk.ae_nonneg] with ξ hle hnn
  rw [Pi.zero_apply] at hnn
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hle hnn

theorem aestronglyMeasurable_spectralExtensionRatio (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat) :
    AEStronglyMeasurable (spectralExtensionRatio sys kHat) sys.systemH.μDual := by
  have hnum := (sys.weil_integral_real (integrable_kHat_sq sys hk)).2.1.aestronglyMeasurable
  have hden := (integrable_restrictedSpectralDensity sys hk).aestronglyMeasurable.pow 2
  exact ((measurable_fst.div measurable_snd).comp_aemeasurable
    (hnum.aemeasurable.prodMk hden.aemeasurable)).aestronglyMeasurable

theorem ae_inv_spectralExtensionRatio (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat) :
    (fun ξH ↦ spectralExtensionRatio sys kHat ξH⁻¹) =ᵐ[sys.systemH.μDual]
      spectralExtensionRatio sys kHat := by
  let _ := sys.instInvInvariantPerp
  have hinv_mk (ξH : PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) :
      QuotientGroup.mk ((ξH.out)⁻¹) = ξH⁻¹ := by
    rw [QuotientGroup.mk_inv, QuotientGroup.out_eq']
  filter_upwards [ae_inv_restrictedSpectralDensity sys hk,
    sys.ae_fibers_of_ae hk.ae_inv] with ξH hden hfib
  rw [spectralExtensionRatio_coset_eq sys kHat (hinv_mk ξH), hden, spectralExtensionRatio_def]
  congr 1
  rw [← integral_inv_eq_self
    (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
      kHat ((ξH.out)⁻¹ * ξPerp.1) ^ 2) sys.μPerp]
  refine integral_congr_ae (hfib.mono fun ξPerp hξPerp ↦ ?_)
  change kHat ((ξH.out)⁻¹ * (ξPerp.1)⁻¹) ^ 2 = kHat (ξH.out * ξPerp.1) ^ 2
  rw [← mul_inv, hξPerp]

/-! ### 3. Construction and Norm Identities for `l2MinimalNormExtOp` (`M : L²(H) →L[ℝ] L²(G)`) -/

/-- Candidate Fourier transform on `Ĝ` for `M g` (`g ∈ L²(H)`). -/
def l2ExtFourierFun (sys : SubgroupFourierDuality G H)
    (kHat : PontryaginDual (Multiplicative G) → ℝ)
    (g : Lp ℝ 2 sys.systemH.μA) (ξ : PontryaginDual (Multiplicative G)) : ℂ :=
  (sys.systemH.plancherelReal g :
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ)
    (QuotientGroup.mk ξ) *
    ((kHat ξ : ℂ) / (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ))

private lemma aestronglyMeasurable_l2ExtFourierFun (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat) (g : Lp ℝ 2 sys.systemH.μA) :
    AEStronglyMeasurable (l2ExtFourierFun sys kHat g) sys.systemG.μDual := by
  have hg_m : AEStronglyMeasurable
      (fun ξ : PontryaginDual (Multiplicative G) ↦
        (sys.systemH.plancherelReal g : _ → ℂ) (QuotientGroup.mk ξ)) sys.systemG.μDual :=
    sys.aestronglyMeasurable_comp_mk (Lp.aestronglyMeasurable _)
  have hk_m : AEStronglyMeasurable (fun ξ ↦ (kHat ξ : ℂ)) sys.systemG.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hk.integrable_kHat.aestronglyMeasurable
  have hkH_m : AEStronglyMeasurable
      (fun ξ : PontryaginDual (Multiplicative G) ↦
        (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ)) sys.systemG.μDual :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (sys.aestronglyMeasurable_comp_mk
        (integrable_restrictedSpectralDensity sys hk).aestronglyMeasurable)
  exact hg_m.mul
    (((measurable_fst.div measurable_snd).comp_aemeasurable
      (hk_m.aemeasurable.prodMk hkH_m.aemeasurable)).aestronglyMeasurable)

private lemma memLp_and_integral_l2ExtFourierFun (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    MemLp (l2ExtFourierFun sys kHat g) 2 sys.systemG.μDual ∧
      ∫ ξ, ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 ∂sys.systemG.μDual =
        ∫ ξH, spectralExtensionRatio sys kHat ξH *
          ‖(sys.systemH.plancherelReal g : _ → ℂ) ξH‖ ^ 2 ∂sys.systemH.μDual ∧
      ∫ ξ, ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 ∂sys.systemG.μDual ≤
        essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual * ‖g‖ ^ 2 := by
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let φH : (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ :=
    sys.systemH.plancherelReal g
  have hφH_int : Integrable (fun ξH ↦ ‖φH ξH‖ ^ 2) sys.systemH.μDual :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (sys.systemH.plancherelReal g))
  have hφH_eq_norm : ∫ ξH, ‖φH ξH‖ ^ 2 ∂sys.systemH.μDual = ‖g‖ ^ 2 := by
    rw [← sys.systemH.plancherelReal.norm_map g, norm_sq_eq_re_inner (𝕜 := ℂ),
      MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae (.of_forall fun ξH ↦ ?_)
    dsimp only [φH]
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hpt_sq (ξ : PontryaginDual (Multiplicative G)) :
      ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 =
        (‖φH (QuotientGroup.mk ξ)‖ ^ 2 /
          restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) ^ 2) * kHat ξ ^ 2 := by
    dsimp only [l2ExtFourierFun, φH]
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, mul_pow, div_pow,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    ring
  have hfib_lin : ∀ᵐ ξH ∂sys.systemH.μDual,
      (∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ENNReal.ofReal (‖l2ExtFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2) ∂sys.μPerp) =
        ENNReal.ofReal (spectralExtensionRatio sys kHat ξH * ‖φH ξH‖ ^ 2) := by
    obtain ⟨hsq_fib, -, -⟩ := sys.weil_integral_real (integrable_kHat_sq sys hk)
    filter_upwards [hsq_fib] with ξH hfib
    have hcongr : (fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
        ENNReal.ofReal (‖l2ExtFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2)) =
        fun ξPerp ↦ ENNReal.ofReal (‖φH ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ^ 2) *
          ENNReal.ofReal (kHat (ξH.out * ξPerp.1) ^ 2) := funext fun ξPerp ↦ by
      rw [hpt_sq, coset_mk_out_mul,
        ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsq_nn : 0 ≤ᵐ[sys.μPerp]
        fun ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ↦
          kHat (ξH.out * ξPerp.1) ^ 2 := .of_forall fun _ ↦ sq_nonneg _
    have hfin := (hasFiniteIntegral_iff_ofReal hsq_nn).mp hfib.hasFiniteIntegral
    have hlin_eq : ∫⁻ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup,
        ENNReal.ofReal (kHat (ξH.out * ξPerp.1) ^ 2) ∂sys.μPerp =
        ENNReal.ofReal (∫ ξPerp, kHat (ξH.out * ξPerp.1) ^ 2 ∂sys.μPerp) := by
      rw [integral_eq_lintegral_of_nonneg_ae hsq_nn hfib.aestronglyMeasurable,
        ENNReal.ofReal_toReal hfin.ne]
    rw [hlin_eq, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      spectralExtensionRatio_def]
    congr 1; ring
  have hS_ae := ae_le_essSup
    (isBoundedUnder_le_of_memLp_top (nonneg_spectralExtensionRatio sys kHat) hA)
  have hS_nn := essSup_nonneg_of_nonneg (nonneg_spectralExtensionRatio sys kHat) hA
  have hAφ_meas : AEStronglyMeasurable
      (fun ξH ↦ spectralExtensionRatio sys kHat ξH * ‖φH ξH‖ ^ 2) sys.systemH.μDual :=
    (aestronglyMeasurable_spectralExtensionRatio sys hk).mul hφH_int.aestronglyMeasurable
  have hAφ_int : Integrable
      (fun ξH ↦ spectralExtensionRatio sys kHat ξH * ‖φH ξH‖ ^ 2) sys.systemH.μDual := by
    refine (hφH_int.const_mul (essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual)).mono'
      hAφ_meas ?_
    filter_upwards [hS_ae] with ξH hle
    rw [Real.norm_of_nonneg (mul_nonneg (nonneg_spectralExtensionRatio sys kHat ξH) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hψ_meas := aestronglyMeasurable_l2ExtFourierFun sys hk g
  have hψ_sq_int : Integrable (fun ξ ↦ ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2) sys.systemG.μDual := by
    have hnn_G : 0 ≤ᵐ[sys.systemG.μDual] fun ξ ↦ ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 :=
      .of_forall fun _ ↦ sq_nonneg _
    have hofReal_m : AEMeasurable
        (fun ξ ↦ ENNReal.ofReal (‖l2ExtFourierFun sys kHat g ξ‖ ^ 2)) sys.systemG.μDual :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hψ_meas.norm.pow 2).aemeasurable
    refine ⟨hψ_meas.norm.pow 2, (hasFiniteIntegral_iff_ofReal hnn_G).mpr ?_⟩
    rw [(sys.weil_lintegral hofReal_m).2.2, lintegral_congr_ae hfib_lin]
    exact (hasFiniteIntegral_iff_ofReal
      (.of_forall fun ξH ↦ mul_nonneg (nonneg_spectralExtensionRatio sys kHat ξH) (sq_nonneg _))).mp
      hAφ_int.hasFiniteIntegral
  have hint_eq : ∫ ξ, ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 ∂sys.systemG.μDual =
      ∫ ξH, spectralExtensionRatio sys kHat ξH * ‖φH ξH‖ ^ 2 ∂sys.systemH.μDual := by
    rw [(sys.weil_integral_real hψ_sq_int).2.2]
    refine integral_congr_ae (.of_forall fun ξH ↦ ?_)
    have hstep (ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup) :
        ‖l2ExtFourierFun sys kHat g (ξH.out * ξPerp.1)‖ ^ 2 =
          (‖φH ξH‖ ^ 2 / restrictedSpectralDensity sys kHat ξH ^ 2) *
            kHat (ξH.out * ξPerp.1) ^ 2 := by
      rw [hpt_sq, coset_mk_out_mul]
    simp_rw [hstep, integral_const_mul, spectralExtensionRatio_def]
    ring
  have hint_le : ∫ ξ, ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 ∂sys.systemG.μDual ≤
      essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual * ‖g‖ ^ 2 := by
    rw [hint_eq, ← hφH_eq_norm, ← integral_const_mul]
    refine integral_mono_ae hAφ_int (hφH_int.const_mul _) ?_
    filter_upwards [hS_ae] with ξH hle
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  exact ⟨(memLp_two_iff_integrable_sq_norm hψ_meas).mpr hψ_sq_int, hint_eq, hint_le⟩

private lemma l2ExtFourierFun_inv_ae_eq_star (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat) (g : Lp ℝ 2 sys.systemH.μA) :
    (fun ξ ↦ l2ExtFourierFun sys kHat g ξ⁻¹) =ᵐ[sys.systemG.μDual]
      fun ξ ↦ star (l2ExtFourierFun sys kHat g ξ) := by
  filter_upwards [sys.ae_comp_mk_of_ae (sys.systemH.plancherelReal_inv_ae_eq_star g),
    sys.ae_comp_mk_of_ae (ae_inv_restrictedSpectralDensity sys hk), hk.ae_inv] with ξ h1 h2 h3
  dsimp only [l2ExtFourierFun]
  rw [QuotientGroup.mk_inv, h1, h2, h3, star_mul', RCLike.star_def, map_div₀,
    Complex.conj_ofReal, Complex.conj_ofReal, ← RCLike.star_def]

private def l2MinimalNormExtFun (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) : Lp ℝ 2 sys.systemG.μA :=
  let _ := sys.systemG.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.systemG.μDual sys.systemG.μDual :=
    Measure.measurePreserving_inv sys.systemG.μDual
  let hmem := (memLp_and_integral_l2ExtFourierFun sys hk hA g).1
  let ψLp := hmem.toLp (l2ExtFourierFun sys kHat g)
  have hLp_inv : (fun ξ ↦ (ψLp : _ → ℂ) ξ⁻¹) =ᵐ[sys.systemG.μDual]
      fun ξ ↦ star ((ψLp : _ → ℂ) ξ) := by
    filter_upwards [hmem.coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
      hmem.coeFn_toLp, l2ExtFourierFun_inv_ae_eq_star sys hk g] with ξ h1 h2 h3
    dsimp only [Function.comp_def] at h1
    rw [h1, h2, h3]
  Classical.choose (sys.systemG.exists_plancherelReal_eq_of_inv_ae_eq_star ψLp hLp_inv)

private lemma plancherelReal_l2MinimalNormExtFun (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    (sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g) :
      PontryaginDual (Multiplicative G) → ℂ) =ᵐ[sys.systemG.μDual]
      l2ExtFourierFun sys kHat g := by
  let _ := sys.systemG.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.systemG.μDual sys.systemG.μDual :=
    Measure.measurePreserving_inv sys.systemG.μDual
  let hmem := (memLp_and_integral_l2ExtFourierFun sys hk hA g).1
  let ψLp := hmem.toLp (l2ExtFourierFun sys kHat g)
  have hLp_inv : (fun ξ ↦ (ψLp : _ → ℂ) ξ⁻¹) =ᵐ[sys.systemG.μDual]
      fun ξ ↦ star ((ψLp : _ → ℂ) ξ) := by
    filter_upwards [hmem.coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
      hmem.coeFn_toLp, l2ExtFourierFun_inv_ae_eq_star sys hk g] with ξ h1 h2 h3
    dsimp only [Function.comp_def] at h1
    rw [h1, h2, h3]
  have hspec : sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g) = ψLp :=
    Classical.choose_spec (sys.systemG.exists_plancherelReal_eq_of_inv_ae_eq_star ψLp hLp_inv)
  rw [hspec]
  exact hmem.coeFn_toLp

/-- Bounded linear operator `M : Lp ℝ 2 sys.systemH.μA →L[ℝ] Lp ℝ 2 sys.systemG.μA` extending
`minimalNormExtOp` when `spectralExtensionRatio sys kHat ∈ L^∞(Ĝ / H⊥)`
(`results.tex` Theorem 3.1). -/
def l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual) :
    Lp ℝ 2 sys.systemH.μA →L[ℝ] Lp ℝ 2 sys.systemG.μA := by
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let S := essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual
  have hS_nn : 0 ≤ S := essSup_nonneg_of_nonneg (nonneg_spectralExtensionRatio sys kHat) hA
  refine LinearMap.mkContinuous
    { toFun := l2MinimalNormExtFun sys hk hA
      map_add' g₁ g₂ := sys.systemG.plancherelReal.injective <| Lp.ext <| by
        filter_upwards [plancherelReal_l2MinimalNormExtFun sys hk hA (g₁ + g₂),
          Lp.coeFn_add (sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g₁))
            (sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g₂)),
          plancherelReal_l2MinimalNormExtFun sys hk hA g₁,
          plancherelReal_l2MinimalNormExtFun sys hk hA g₂,
          sys.ae_comp_mk_of_ae
            (Lp.coeFn_add (sys.systemH.plancherelReal g₁)
              (sys.systemH.plancherelReal g₂))] with ξ h1 h2 h3 h4 h5
        rw [map_add, h1, h2, Pi.add_apply, h3, h4]
        dsimp only [l2ExtFourierFun]
        rw [sys.systemH.plancherelReal.map_add, h5, Pi.add_apply, add_mul]
      map_smul' c g := sys.systemG.plancherelReal.injective <| Lp.ext <| by
        filter_upwards [plancherelReal_l2MinimalNormExtFun sys hk hA (c • g),
          Lp.coeFn_smul c (sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g)),
          plancherelReal_l2MinimalNormExtFun sys hk hA g,
          sys.ae_comp_mk_of_ae (Lp.coeFn_smul c (sys.systemH.plancherelReal g))]
          with ξ h1 h2 h3 h4
        rw [RingHom.id_apply, map_smul, h1, h2, Pi.smul_apply, h3, Complex.real_smul]
        dsimp only [l2ExtFourierFun]
        rw [sys.systemH.plancherelReal.map_smul, h4, Pi.smul_apply, Complex.real_smul, mul_assoc] }
    (Real.sqrt S)
    (fun g ↦ by
      have hsq : ‖l2MinimalNormExtFun sys hk hA g‖ ^ 2 ≤ (Real.sqrt S * ‖g‖) ^ 2 := by
        rw [← sys.systemG.plancherelReal.norm_map, norm_sq_eq_re_inner (𝕜 := ℂ),
          MeasureTheory.L2.inner_def,
          ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
        have hcongr : (fun ξ ↦
            RCLike.re ⟪(sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g) : _ → ℂ) ξ,
              (sys.systemG.plancherelReal (l2MinimalNormExtFun sys hk hA g) : _ → ℂ) ξ⟫_ℂ)
            =ᵐ[sys.systemG.μDual] fun ξ ↦ ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 := by
          filter_upwards [plancherelReal_l2MinimalNormExtFun sys hk hA g] with ξ hξ
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξ]
        rw [integral_congr_ae hcongr, mul_pow, Real.sq_sqrt hS_nn]
        exact (memLp_and_integral_l2ExtFourierFun sys hk hA g).2.2
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq)

/-- Fourier-side characterization of `l2MinimalNormExtOp` a.e. on `Ĝ` (`results.tex` line 28). -/
theorem l2MinimalNormExtOp_plancherelReal_ae (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    (sys.systemG.plancherelReal (l2MinimalNormExtOp sys hk hA g) :
      PontryaginDual (Multiplicative G) → ℂ) =ᵐ[sys.systemG.μDual]
      l2ExtFourierFun sys kHat g :=
  plancherelReal_l2MinimalNormExtFun sys hk hA g

/-- Coset Fourier formula for `l2MinimalNormExtOp`: for a.e. `ξH ∈ Ĝ / H⊥` and a.e. `ξPerp ∈ H⊥`,
`(M g)ˆ(ξH.out * ξPerp.1) = ĝ(ξH) · k̂(ξH.out * ξPerp.1) / k̂_H(ξH)`. -/
theorem l2MinimalNormExtOp_plancherelReal_coset_ae (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    ∀ᵐ ξH ∂sys.systemH.μDual,
      ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
        (sys.systemG.plancherelReal (l2MinimalNormExtOp sys hk hA g) : _ → ℂ)
          (ξH.out * ξPerp.1) =
          (sys.systemH.plancherelReal g : _ → ℂ) ξH *
            ((kHat (ξH.out * ξPerp.1) : ℂ) /
              (restrictedSpectralDensity sys kHat ξH : ℂ)) := by
  filter_upwards [sys.ae_fibers_of_ae (l2MinimalNormExtOp_plancherelReal_ae sys hk hA g)]
    with ξH hξH
  filter_upwards [hξH] with ξPerp hξPerp
  rw [hξPerp]
  dsimp only [l2ExtFourierFun]
  rw [coset_mk_out_mul]

/-- Plancherel quadratic-form identity `‖M g‖² = ∫ A(ξ_H) |ĝ(ξ_H)|² dξ_H`
(`proofs.tex` lines 16–20). -/
theorem norm_sq_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 =
      ∫ ξH, spectralExtensionRatio sys kHat ξH *
        ‖(sys.systemH.plancherelReal g : _ → ℂ) ξH‖ ^ 2 ∂sys.systemH.μDual := by
  rw [← sys.systemG.plancherelReal.norm_map, norm_sq_eq_re_inner (𝕜 := ℂ),
    MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  have hcongr : (fun ξ ↦
      RCLike.re ⟪(sys.systemG.plancherelReal (l2MinimalNormExtOp sys hk hA g) : _ → ℂ) ξ,
        (sys.systemG.plancherelReal (l2MinimalNormExtOp sys hk hA g) : _ → ℂ) ξ⟫_ℂ)
      =ᵐ[sys.systemG.μDual] fun ξ ↦ ‖l2ExtFourierFun sys kHat g ξ‖ ^ 2 := by
    filter_upwards [l2MinimalNormExtOp_plancherelReal_ae sys hk hA g] with ξ hξ
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξ]
  rw [integral_congr_ae hcongr]
  exact (memLp_and_integral_l2ExtFourierFun sys hk hA g).2.1

/-- Compatibility `M|_{\mathcal{N}(H)} = M_W` in `L²(G)` (`results.tex` line 44). -/
@[simp]
theorem l2MinimalNormExtOp_toLp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : StationaryRKHS (hk.restrictSubgroup sys hkH_top)) :
    (minimalNormExtOp sys hk hkH_top g).toLp = l2MinimalNormExtOp sys hk hA g.toLp := by
  refine sys.systemG.plancherelReal.injective (Lp.ext ?_)
  have hfHat_M := minimalNormExtOp_fHat_ae sys hk hkH_top g
  rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, ← StationaryRKHS.toLp_def] at hfHat_M
  filter_upwards [hfHat_M, l2MinimalNormExtOp_plancherelReal_ae sys hk hA g.toLp] with ξ h1 h2
  rw [h1, h2, extFourierFun_def]
  dsimp only [l2ExtFourierFun]
  rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, StationaryRKHS.toLp_def]

/-- Uniqueness of bounded `L²` extensions of `minimalNormExtOp` when `𝒩(H)` is dense in `L²(H)`
(`proofs.tex` line 71, `results.tex` line 98). -/
theorem l2MinimalNormExtOp_unique_of_dense (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (hdense : DenseRange (StationaryRKHS.toLpCLM (hk := hk.restrictSubgroup sys hkH_top)))
    {M' : Lp ℝ 2 sys.systemH.μA →L[ℝ] Lp ℝ 2 sys.systemG.μA}
    (hM' : ∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      M' g.toLp = (minimalNormExtOp sys hk hkH_top g).toLp) :
    M' = l2MinimalNormExtOp sys hk hA := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine DenseRange.induction_on hdense u
    (isClosed_eq M'.continuous (l2MinimalNormExtOp sys hk hA).continuous) fun g ↦ ?_
  rw [StationaryRKHS.toLpCLM_apply, hM', l2MinimalNormExtOp_toLp]

/-- Exact operator norm squared identity `‖M‖² = essSup A` (`results.tex` line 46,
`proofs.tex` lines 31–70). -/
theorem opNorm_sq_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual) :
    ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 =
      essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual := by
  let _ := sys.systemH.instHaarDual
  let _ := sys.systemH.instSigmaFiniteDual
  let _ := sys.systemH.instInvInvariantDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let μ := sys.systemH.μDual
  let A := spectralExtensionRatio sys kHat
  let S := essSup A μ
  have hS_nn : 0 ≤ S := essSup_nonneg_of_nonneg (nonneg_spectralExtensionRatio sys kHat) hA
  have hle_op : ‖l2MinimalNormExtOp sys hk hA‖ ≤ Real.sqrt S :=
    (l2MinimalNormExtOp sys hk hA).opNorm_le_bound (Real.sqrt_nonneg _) fun g ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [norm_sq_l2MinimalNormExtOp, mul_pow, Real.sq_sqrt hS_nn,
        ← (memLp_and_integral_l2ExtFourierFun sys hk hA g).2.1]
      exact (memLp_and_integral_l2ExtFourierFun sys hk hA g).2.2
  have hub : ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 ≤ S :=
    (pow_le_pow_left₀ (norm_nonneg _) hle_op 2).trans_eq (Real.sq_sqrt hS_nn)
  refine le_antisymm hub (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have hA_m := aestronglyMeasurable_spectralExtensionRatio sys hk
  let A₀ := hA_m.mk A
  have hA₀_meas : Measurable A₀ := hA_m.stronglyMeasurable_mk.measurable
  let ASymm : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ :=
    fun ξH ↦ (A₀ ξH + A₀ ξH⁻¹) / 2
  have hASymm_meas : Measurable ASymm :=
    ((hA₀_meas.add (hA₀_meas.comp continuous_inv.measurable)).div_const 2)
  have hASymm_ae : ASymm =ᵐ[μ] A := by
    have hmp : MeasurePreserving Inv.inv μ μ := Measure.measurePreserving_inv μ
    filter_upwards [hA_m.ae_eq_mk,
      hA_m.ae_eq_mk.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
      ae_inv_spectralExtensionRatio sys hk] with ξH h1 h2 hinv
    dsimp only [Function.comp_def] at h2
    dsimp only [ASymm, A₀, A]
    rw [← h1, ← h2, hinv]
    ring
  let E : Set (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) := {ξH | S - ε < ASymm ξH}
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hASymm_meas
  have hEsym (ξH) : ξH⁻¹ ∈ E ↔ ξH ∈ E := by
    simp only [E, Set.mem_ofPred_eq, ASymm, inv_inv, add_comm]
  have hEpos : μ E ≠ 0 := fun h0 ↦ by
    have hno : ∀ᵐ ξH ∂μ, ASymm ξH ≤ S - ε :=
      ae_iff.mpr (by convert h0 using 2; ext; simp [E])
    have hae_le : A ≤ᵐ[μ] fun _ ↦ S - ε := by
      filter_upwards [hASymm_ae.symm, hno] with ξH h1 h2
      rwa [h1]
    have hS_le : S ≤ S - ε :=
      essSup_le_of_ae_le _ hae_le
        (isCoboundedUnder_le_of_nonneg (nonneg_spectralExtensionRatio sys kHat))
    linarith
  obtain ⟨F, hFm, hFE, hFsym, hFpos, hFfin⟩ :=
    exists_symm_measurableSet_pos_lt_top μ hEm hEsym hEpos
  have hF_toReal_pos : 0 < (μ F).toReal :=
    ENNReal.toReal_pos hFpos.ne' hFfin.ne
  let c : ℝ := (Real.sqrt (μ F).toReal)⁻¹
  let φ : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ :=
    F.indicator fun _ ↦ (c : ℂ)
  have hφ_mem : MemLp φ 2 μ :=
    memLp_indicator_const 2 hFm.nullMeasurableSet (c : ℂ) (Or.inr hFfin.ne)
  have hφ_inv : (fun ξH ↦ (hφ_mem.toLp φ : _ → ℂ) ξH⁻¹) =ᵐ[μ]
      fun ξH ↦ star ((hφ_mem.toLp φ : _ → ℂ) ξH) := by
    have hmp : MeasurePreserving Inv.inv μ μ := Measure.measurePreserving_inv μ
    filter_upwards [hφ_mem.coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
      hφ_mem.coeFn_toLp] with ξH h1 h2
    dsimp only [Function.comp_def] at h1
    rw [h1, h2]
    by_cases hmem : ξH ∈ F
    · have hmem_inv : ξH⁻¹ ∈ F := (hFsym ξH).mpr hmem
      simp [φ, hmem, hmem_inv, RCLike.star_def]
    · have hmem_inv : ξH⁻¹ ∉ F := mt (hFsym ξH).mp hmem
      simp [φ, hmem, hmem_inv]
  obtain ⟨g, hg⟩ := sys.systemH.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ_mem.toLp φ) hφ_inv
  have hg_norm_sq : ‖g‖ ^ 2 = 1 := by
    rw [← sys.systemH.plancherelReal.norm_map g, hg, norm_sq_eq_re_inner (𝕜 := ℂ),
      MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    have hcongr : (fun ξH ↦ RCLike.re ⟪(hφ_mem.toLp φ : _ → ℂ) ξH,
        (hφ_mem.toLp φ : _ → ℂ) ξH⟫_ℂ) =ᵐ[μ] F.indicator (fun _ ↦ c ^ 2) := by
      filter_upwards [hφ_mem.coeFn_toLp] with ξH hξH
      rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξH]
      by_cases hmem : ξH ∈ F <;> simp [φ, hmem, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hcongr, integral_indicator hFm, setIntegral_const, smul_eq_mul,
      measureReal_def]
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hF_toReal_pos.le, mul_inv_cancel₀ hF_toReal_pos.ne']
  have hg_norm : ‖g‖ = 1 :=
    (sq_eq_one_iff.mp hg_norm_sq).resolve_right (by linarith [norm_nonneg g])
  have hMg_ge : S - ε ≤ ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 := by
    rw [norm_sq_l2MinimalNormExtOp, hg]
    have hcongr : (fun ξH ↦ A ξH * ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) =ᵐ[μ]
        F.indicator (fun ξH ↦ c ^ 2 * ASymm ξH) := by
      filter_upwards [hφ_mem.coeFn_toLp, hASymm_ae] with ξH hξH hAs
      rw [hξH, ← hAs]
      by_cases hmem : ξH ∈ F
      · simp [φ, hmem, Real.norm_eq_abs, sq_abs, mul_comm]
      · simp [φ, hmem]
    rw [integral_congr_ae hcongr, integral_indicator hFm]
    have hint_on : IntegrableOn (fun ξH ↦ c ^ 2 * ASymm ξH) F μ := by
      rw [← integrable_indicator_iff hFm]
      have hφ_sq : Integrable (fun ξH ↦ ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp (hφ_mem.toLp φ))
      have hAφ_int : Integrable (fun ξH ↦ A ξH * ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) μ := by
        refine (hφ_sq.const_mul S).mono'
          (hA_m.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
        filter_upwards [ae_le_essSup
          (isBoundedUnder_le_of_memLp_top (nonneg_spectralExtensionRatio sys kHat) hA)]
          with ξH hle
        rw [Real.norm_of_nonneg (mul_nonneg (nonneg_spectralExtensionRatio sys kHat ξH)
          (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      exact hAφ_int.congr hcongr
    have hconst_on : IntegrableOn (fun _ ↦ c ^ 2 * (S - ε)) F μ :=
      integrableOn_const (hs := hFfin.ne)
    have hmono := setIntegral_mono_on hconst_on hint_on hFm fun ξH hξH ↦
      mul_le_mul_of_nonneg_left (le_of_lt (hFE hξH)) (sq_nonneg c)
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hmono
    have hlhs_eq : (μ F).toReal * (c ^ 2 * (S - ε)) = S - ε := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hF_toReal_pos.le, ← mul_assoc,
        mul_inv_cancel₀ hF_toReal_pos.ne', one_mul]
    linarith
  have hMg_le : ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 ≤ ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 := by
    have h1 := (l2MinimalNormExtOp sys hk hA).le_opNorm g
    rw [hg_norm, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- Corollary `‖M‖ = √(essSup A)` and equality with `√((eLpNorm A ⊤ μ).toReal)`. -/
theorem opNorm_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual) :
    ‖l2MinimalNormExtOp sys hk hA‖ =
      Real.sqrt (essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual) := by
  rw [← opNorm_sq_l2MinimalNormExtOp sys hk hA, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise quadratic lower bound `essInf A * ‖g‖² ≤ ‖M g‖²` for all `g ∈ L²(H)`
(`proofs.tex` lines 77–85). -/
theorem essInf_mul_norm_sq_le_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual * ‖g‖ ^ 2 ≤
      ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 := by
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let μ := sys.systemH.μDual
  let A := spectralExtensionRatio sys kHat
  let φH := sys.systemH.plancherelReal g
  have hφH_int : Integrable (fun ξH ↦ ‖(φH : _ → ℂ) ξH‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp φH)
  have hφH_eq : ∫ ξH, ‖(φH : _ → ℂ) ξH‖ ^ 2 ∂μ = ‖g‖ ^ 2 := by
    rw [← sys.systemH.plancherelReal.norm_map g, norm_sq_eq_re_inner (𝕜 := ℂ),
      MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae (.of_forall fun ξH ↦ ?_)
    dsimp only [φH]
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hAφ_int : Integrable (fun ξH ↦ A ξH * ‖(φH : _ → ℂ) ξH‖ ^ 2) μ := by
    refine (hφH_int.const_mul (essSup A μ)).mono'
      ((aestronglyMeasurable_spectralExtensionRatio sys hk).mul hφH_int.aestronglyMeasurable) ?_
    filter_upwards [ae_le_essSup
      (isBoundedUnder_le_of_memLp_top (nonneg_spectralExtensionRatio sys kHat) hA)] with ξH hle
    rw [Real.norm_of_nonneg (mul_nonneg (nonneg_spectralExtensionRatio sys kHat ξH) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  rw [norm_sq_l2MinimalNormExtOp, ← hφH_eq, ← integral_const_mul]
  refine integral_mono_ae (hφH_int.const_mul _) hAφ_int ?_
  filter_upwards [ae_essInf_le
    (isBoundedUnder_ge_of_nonneg (nonneg_spectralExtensionRatio sys kHat))] with ξH hge
  exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)

/-- Exact unit-sphere infimum identity `inf_{‖g‖=1} ‖M g‖² = essInf A`
(`results.tex` line 50, `proofs.tex` lines 73–106). -/
theorem inf_norm_sq_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual) :
    sInf ((fun g : Lp ℝ 2 sys.systemH.μA ↦ ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2) ''
        {g | ‖g‖ = 1}) =
      essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual := by
  let _ := sys.systemH.instHaarDual
  let _ := sys.systemH.instSigmaFiniteDual
  let _ := sys.systemH.instInvInvariantDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let μ := sys.systemH.μDual
  let A := spectralExtensionRatio sys kHat
  let I := essInf A μ
  let Sset : Set ℝ :=
    (fun g : Lp ℝ 2 sys.systemH.μA ↦ ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2) '' {g | ‖g‖ = 1}
  have hbdd : BddBelow Sset := by
    refine ⟨I, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have h1 := essInf_mul_norm_sq_le_l2MinimalNormExtOp sys hk hA g
    rwa [Set.mem_ofPred_eq.mp hg, one_pow, mul_one] at h1
  have hex_unit : ∀ ε > 0, ∃ g : Lp ℝ 2 sys.systemH.μA,
      ‖g‖ = 1 ∧ ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2 ≤ I + ε := fun ε hε ↦ by
    have hA_m := aestronglyMeasurable_spectralExtensionRatio sys hk
    let A₀ := hA_m.mk A
    have hA₀_meas : Measurable A₀ := hA_m.stronglyMeasurable_mk.measurable
    let ASymm : (PontryaginDual (Multiplicative G) ⧸
        PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ :=
      fun ξH ↦ (A₀ ξH + A₀ ξH⁻¹) / 2
    have hASymm_meas : Measurable ASymm :=
      (hA₀_meas.add (hA₀_meas.comp continuous_inv.measurable)).div_const 2
    have hASymm_ae : ASymm =ᵐ[μ] A := by
      have hmp : MeasurePreserving Inv.inv μ μ := Measure.measurePreserving_inv μ
      filter_upwards [hA_m.ae_eq_mk,
        hA_m.ae_eq_mk.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
        ae_inv_spectralExtensionRatio sys hk] with ξH h1 h2 hinv
      dsimp only [Function.comp_def] at h2
      dsimp only [ASymm, A₀, A]
      rw [← h1, ← h2, hinv]; ring
    let E : Set (PontryaginDual (Multiplicative G) ⧸
        PontryaginDual.dualAnnihilator H.toSubgroup) := {ξH | ASymm ξH < I + ε}
    have hEm : MeasurableSet E := measurableSet_lt hASymm_meas measurable_const
    have hEsym (ξH) : ξH⁻¹ ∈ E ↔ ξH ∈ E := by
      simp only [E, Set.mem_ofPred_eq, ASymm, inv_inv, add_comm]
    have hEpos : μ E ≠ 0 := fun h0 ↦ by
      have hno : ∀ᵐ ξH ∂μ, I + ε ≤ ASymm ξH :=
        ae_iff.mpr (by convert h0 using 2; ext; simp [E])
      have hae_ge : (fun _ ↦ I + ε) ≤ᵐ[μ] A := by
        filter_upwards [hASymm_ae.symm, hno] with ξH h1 h2
        rwa [h1]
      have hI_ge : I + ε ≤ I :=
        le_essInf_of_ae_le _ hae_ge
          (isCoboundedUnder_ge_of_memLp_top (nonneg_spectralExtensionRatio sys kHat) hA)
      linarith
    obtain ⟨F, hFm, hFE, hFsym, hFpos, hFfin⟩ :=
      exists_symm_measurableSet_pos_lt_top μ hEm hEsym hEpos
    have hF_toReal_pos : 0 < (μ F).toReal := ENNReal.toReal_pos hFpos.ne' hFfin.ne
    let c : ℝ := (Real.sqrt (μ F).toReal)⁻¹
    let φ : (PontryaginDual (Multiplicative G) ⧸
        PontryaginDual.dualAnnihilator H.toSubgroup) → ℂ :=
      F.indicator fun _ ↦ (c : ℂ)
    have hφ_mem : MemLp φ 2 μ :=
      memLp_indicator_const 2 hFm.nullMeasurableSet (c : ℂ) (Or.inr hFfin.ne)
    have hφ_inv : (fun ξH ↦ (hφ_mem.toLp φ : _ → ℂ) ξH⁻¹) =ᵐ[μ]
        fun ξH ↦ star ((hφ_mem.toLp φ : _ → ℂ) ξH) := by
      have hmp : MeasurePreserving Inv.inv μ μ := Measure.measurePreserving_inv μ
      filter_upwards [hφ_mem.coeFn_toLp.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae,
        hφ_mem.coeFn_toLp] with ξH h1 h2
      dsimp only [Function.comp_def] at h1
      rw [h1, h2]
      by_cases hmem : ξH ∈ F
      · simp [φ, hmem, (hFsym ξH).mpr hmem, RCLike.star_def]
      · simp [φ, hmem, mt (hFsym ξH).mp hmem]
    obtain ⟨g, hg⟩ := sys.systemH.exists_plancherelReal_eq_of_inv_ae_eq_star (hφ_mem.toLp φ) hφ_inv
    have hg_norm_sq : ‖g‖ ^ 2 = 1 := by
      rw [← sys.systemH.plancherelReal.norm_map g, hg, norm_sq_eq_re_inner (𝕜 := ℂ),
        MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
      have hcongr : (fun ξH ↦ RCLike.re ⟪(hφ_mem.toLp φ : _ → ℂ) ξH,
          (hφ_mem.toLp φ : _ → ℂ) ξH⟫_ℂ) =ᵐ[μ] F.indicator (fun _ ↦ c ^ 2) := by
        filter_upwards [hφ_mem.coeFn_toLp] with ξH hξH
        rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hξH]
        by_cases hmem : ξH ∈ F <;> simp [φ, hmem, Real.norm_eq_abs, sq_abs]
      rw [integral_congr_ae hcongr, integral_indicator hFm, setIntegral_const, smul_eq_mul,
        measureReal_def]
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hF_toReal_pos.le, mul_inv_cancel₀ hF_toReal_pos.ne']
    have hg_norm : ‖g‖ = 1 :=
      (sq_eq_one_iff.mp hg_norm_sq).resolve_right (by linarith [norm_nonneg g])
    refine ⟨g, hg_norm, ?_⟩
    rw [norm_sq_l2MinimalNormExtOp, hg]
    have hcongr : (fun ξH ↦ A ξH * ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) =ᵐ[μ]
        F.indicator (fun ξH ↦ c ^ 2 * ASymm ξH) := by
      filter_upwards [hφ_mem.coeFn_toLp, hASymm_ae] with ξH hξH hAs
      rw [hξH, ← hAs]
      by_cases hmem : ξH ∈ F
      · simp [φ, hmem, Real.norm_eq_abs, sq_abs, mul_comm]
      · simp [φ, hmem]
    rw [integral_congr_ae hcongr, integral_indicator hFm]
    have hint_on : IntegrableOn (fun ξH ↦ c ^ 2 * ASymm ξH) F μ := by
      rw [← integrable_indicator_iff hFm]
      have hφ_sq : Integrable (fun ξH ↦ ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) μ :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp (hφ_mem.toLp φ))
      have hAφ_int : Integrable (fun ξH ↦ A ξH * ‖(hφ_mem.toLp φ : _ → ℂ) ξH‖ ^ 2) μ := by
        refine (hφ_sq.const_mul (essSup A μ)).mono'
          (hA_m.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) ?_
        filter_upwards [ae_le_essSup
          (isBoundedUnder_le_of_memLp_top (nonneg_spectralExtensionRatio sys kHat) hA)]
          with ξH hle
        rw [Real.norm_of_nonneg (mul_nonneg (nonneg_spectralExtensionRatio sys kHat ξH)
          (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      exact hAφ_int.congr hcongr
    have hconst_on : IntegrableOn (fun _ ↦ c ^ 2 * (I + ε)) F μ :=
      integrableOn_const (hs := hFfin.ne)
    have hmono := setIntegral_mono_on hint_on hconst_on hFm fun ξH hξH ↦
      mul_le_mul_of_nonneg_left (le_of_lt (hFE hξH)) (sq_nonneg c)
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at hmono
    have hrhs_eq : (μ F).toReal * (c ^ 2 * (I + ε)) = I + ε := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hF_toReal_pos.le, ← mul_assoc,
        mul_inv_cancel₀ hF_toReal_pos.ne', one_mul]
    linarith
  obtain ⟨g₁, hg₁, -⟩ := hex_unit 1 zero_lt_one
  have hne : Sset.Nonempty := ⟨_, ⟨g₁, hg₁, rfl⟩⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨g, hg, hle⟩ := hex_unit ε hε
    exact (csInf_le hbdd ⟨g, hg, rfl⟩).trans hle
  · refine le_csInf hne ?_
    rintro _ ⟨g, hg, rfl⟩
    have h1 := essInf_mul_norm_sq_le_l2MinimalNormExtOp sys hk hA g
    rwa [Set.mem_ofPred_eq.mp hg, one_pow, mul_one] at h1

/-- Two-sided norm equivalence for `l2MinimalNormExtOp` (`results.tex` lines 14–22): for every
`g ∈ L²(H)`, `√(essInf A) ‖g‖ ≤ ‖M g‖ ≤ √(essSup A) ‖g‖`. -/
theorem two_sided_norm_bounds_l2MinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    (g : Lp ℝ 2 sys.systemH.μA) :
    Real.sqrt (essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual) * ‖g‖ ≤
        ‖l2MinimalNormExtOp sys hk hA g‖ ∧
      ‖l2MinimalNormExtOp sys hk hA g‖ ≤
        Real.sqrt (essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual) * ‖g‖ := by
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  have hI_nn := essInf_nonneg_of_nonneg (nonneg_spectralExtensionRatio sys kHat) hA
  refine ⟨(sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt hI_nn]
    exact essInf_mul_norm_sq_le_l2MinimalNormExtOp sys hk hA g
  · rw [← opNorm_l2MinimalNormExtOp sys hk hA]
    exact (l2MinimalNormExtOp sys hk hA).le_opNorm g

/-! ### 4. Interpolation Restriction `interpMinimalNormExtOp` (`M_θ : 𝒩(H)_θ →L[ℝ] 𝒩(G)_θ`) -/

/-- Restriction `M_θ : InterpolationRKHS hkH θ →L[ℝ] InterpolationRKHS hk θ` of
`l2MinimalNormExtOp` for `θ ∈ [0, 1]` (`results.tex` lines 52–55). -/
def interpMinimalNormExtOp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    InterpolationRKHS (hk.restrictSubgroup sys hkH_top) θ →L[ℝ] InterpolationRKHS hk θ :=
  interpolatedOperator (minimalNormExtOp sys hk hkH_top) (l2MinimalNormExtOp sys hk hA)
    (l2MinimalNormExtOp_toLp sys hk hkH_top hA) hθ

@[simp]
theorem interpMinimalNormExtOp_toLp (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (f : InterpolationRKHS (hk.restrictSubgroup sys hkH_top) θ) :
    (interpMinimalNormExtOp sys hk hkH_top hA hθ f).toLp =
      l2MinimalNormExtOp sys hk hA f.toLp := by
  delta interpMinimalNormExtOp
  exact interpolatedOperator_toLp _ _ _ hθ f

/-- Operator norm bound `‖M_θ‖ ≤ (essSup A) ^ (θ / 2)` (`results.tex` line 54,
`proofs.tex` lines 107–115). -/
theorem norm_interpMinimalNormExtOp_le (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖interpMinimalNormExtOp sys hk hkH_top hA hθ‖ ≤
      essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ^ (θ / 2) := by
  let _ := sys.systemH.instHaarDual
  have _ : NeZero sys.systemH.μDual := neZero_of_isHaarMeasure sys.systemH.μDual
  let S := essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual
  have hS_nn : 0 ≤ S := essSup_nonneg_of_nonneg (nonneg_spectralExtensionRatio sys kHat) hA
  have h1 := norm_interpolatedOperator_le (minimalNormExtOp sys hk hkH_top)
    (l2MinimalNormExtOp sys hk hA) (l2MinimalNormExtOp_toLp sys hk hkH_top hA) hθ
  have h0_le : ‖minimalNormExtOp sys hk hkH_top‖ ^ (1 - θ) ≤ 1 := by
    calc ‖minimalNormExtOp sys hk hkH_top‖ ^ (1 - θ)
        ≤ (1 : ℝ) ^ (1 - θ) :=
          Real.rpow_le_rpow (norm_nonneg _) (opNorm_minimalNormExtOp_le sys hk hkH_top)
            (sub_nonneg.mpr hθ.2)
      _ = 1 := Real.one_rpow _
  have hM_eq : ‖l2MinimalNormExtOp sys hk hA‖ ^ θ = S ^ (θ / 2) := by
    rw [opNorm_l2MinimalNormExtOp sys hk hA, Real.sqrt_eq_rpow, ← Real.rpow_mul hS_nn]
    congr 1; ring
  calc ‖interpMinimalNormExtOp sys hk hkH_top hA hθ‖
      ≤ ‖minimalNormExtOp sys hk hkH_top‖ ^ (1 - θ) * ‖l2MinimalNormExtOp sys hk hA‖ ^ θ := h1
    _ ≤ 1 * ‖l2MinimalNormExtOp sys hk hA‖ ^ θ :=
        mul_le_mul_of_nonneg_right h0_le (Real.rpow_nonneg (norm_nonneg _) _)
    _ = S ^ (θ / 2) := by rw [one_mul, hM_eq]

/-- Combined statement of Theorem 3.1 (`\label{Theorem:MainResult}`, `results.tex` lines 25–56). -/
theorem main_result_minimal_norm_extension (sys : SubgroupFourierDuality G H)
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel sys.systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual)
    (hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual) :
    (∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      ∀ᵐ ξH ∂sys.systemH.μDual,
        ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
          (minimalNormExtOp sys hk hkH_top g).fHat (ξH.out * ξPerp.1) =
            g.fHat ξH *
              ((kHat (ξH.out * ξPerp.1) : ℂ) /
                (restrictedSpectralDensity sys kHat ξH : ℂ))) ∧
    (∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      (minimalNormExtOp sys hk hkH_top g).toLp = l2MinimalNormExtOp sys hk hA g.toLp) ∧
    ‖l2MinimalNormExtOp sys hk hA‖ ^ 2 =
      essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ∧
    sInf ((fun g : Lp ℝ 2 sys.systemH.μA ↦ ‖l2MinimalNormExtOp sys hk hA g‖ ^ 2) ''
        {g | ‖g‖ = 1}) =
      essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual ∧
    (∀ {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1),
      ‖interpMinimalNormExtOp sys hk hkH_top hA hθ‖ ≤
        essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ^ (θ / 2)) :=
  ⟨minimalNormExtOp_fHat_coset_ae sys hk hkH_top,
    l2MinimalNormExtOp_toLp sys hk hkH_top hA,
    opNorm_sq_l2MinimalNormExtOp sys hk hA,
    inf_norm_sq_l2MinimalNormExtOp sys hk hA,
    fun hθ ↦ norm_interpMinimalNormExtOp_le sys hk hkH_top hA hθ⟩

end MainResult

/-! ### 5. Pure-LCA Instantiation of Theorem 3.1 (`main_result_lca`) -/

section PureLCA

/-- Pure locally compact abelian group instantiation of Theorem 3.1,
constructing the Pontryagin–Plancherel–Weil duality natively via `canonicalSubgroupFourierDuality`
from `(G, H, μG, μH)` without any external `SubgroupFourierDuality` parameter. -/
theorem main_result_lca {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : AddSubgroup G} (hH : IsClosed (H : Set G))
    [MeasurableSpace (PontryaginDual (Multiplicative H))]
    [BorelSpace (PontryaginDual (Multiplicative H))]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [SigmaCompactSpace (PontryaginDual (Multiplicative G))]
    [MeasurableSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    [BorelSpace
      (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
    (μG : Measure G) [μG.IsAddHaarMeasure] [μG.Regular]
    (μH : Measure H) [μH.IsAddHaarMeasure] [μH.Regular]
    {k : G → G → ℝ} {kHat : PontryaginDual (Multiplicative G) → ℝ}
    (hk : IsStationaryKernel (canonicalSubgroupFourierDuality hH μG μH).systemG k kHat)
    (hkH_top : MemLp (restrictedSpectralDensity (canonicalSubgroupFourierDuality hH μG μH) kHat) ⊤
      (canonicalSubgroupFourierDuality hH μG μH).systemH.μDual) :
    let sys := canonicalSubgroupFourierDuality hH μG μH
    (∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      (minimalNormExtOp sys hk hkH_top g).fHat =ᵐ[sys.systemG.μDual]
        fun ξ ↦ g.fHat (QuotientGroup.mk ξ) *
          ((kHat ξ : ℂ) /
            (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ))) ∧
    (∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
      ∀ᵐ ξH ∂sys.systemH.μDual,
        ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
          (minimalNormExtOp sys hk hkH_top g).fHat (ξH.out * ξPerp.1) =
            g.fHat ξH *
              ((kHat (ξH.out * ξPerp.1) : ℂ) /
                (restrictedSpectralDensity sys kHat ξH : ℂ))) ∧
    (MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual →
      ∃ M : Lp ℝ 2 sys.systemH.μA →L[ℝ] Lp ℝ 2 sys.systemG.μA,
        (∀ g : Lp ℝ 2 sys.systemH.μA,
          (sys.systemG.plancherelReal (M g) : _ → ℂ) =ᵐ[sys.systemG.μDual]
            fun ξ ↦ (sys.systemH.plancherelReal g : _ → ℂ) (QuotientGroup.mk ξ) *
              ((kHat ξ : ℂ) /
                (restrictedSpectralDensity sys kHat (QuotientGroup.mk ξ) : ℂ))) ∧
        (∀ g : Lp ℝ 2 sys.systemH.μA,
          ∀ᵐ ξH ∂sys.systemH.μDual,
            ∀ᵐ ξPerp : PontryaginDual.dualAnnihilator H.toSubgroup ∂sys.μPerp,
              (sys.systemG.plancherelReal (M g) : _ → ℂ) (ξH.out * ξPerp.1) =
                (sys.systemH.plancherelReal g : _ → ℂ) ξH *
                  ((kHat (ξH.out * ξPerp.1) : ℂ) /
                    (restrictedSpectralDensity sys kHat ξH : ℂ))) ∧
        (∀ g : StationaryRKHS (hk.restrictSubgroup sys hkH_top),
          (minimalNormExtOp sys hk hkH_top g).toLp = M g.toLp) ∧
        ‖M‖ ^ 2 = essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ∧
        sInf ((fun g : Lp ℝ 2 sys.systemH.μA ↦ ‖M g‖ ^ 2) '' {g | ‖g‖ = 1}) =
          essInf (spectralExtensionRatio sys kHat) sys.systemH.μDual ∧
        ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
          ∃ Mθ : InterpolationRKHS (hk.restrictSubgroup sys hkH_top) θ →L[ℝ]
              InterpolationRKHS hk θ,
            (∀ f, (Mθ f).toLp = M f.toLp) ∧
            ‖Mθ‖ ≤ essSup (spectralExtensionRatio sys kHat) sys.systemH.μDual ^ (θ / 2)) := by
  let sys := canonicalSubgroupFourierDuality hH μG μH
  refine ⟨fun g ↦ (minimalNormExtOp_fHat_ae sys hk hkH_top g).mono fun ξ hξ ↦ ?_,
    minimalNormExtOp_fHat_coset_ae sys hk hkH_top,
    fun hA ↦ ⟨l2MinimalNormExtOp sys hk hA,
      fun g ↦ (l2MinimalNormExtOp_plancherelReal_ae sys hk hA g).mono fun ξ hξ ↦ ?_,
      l2MinimalNormExtOp_plancherelReal_coset_ae sys hk hA,
      l2MinimalNormExtOp_toLp sys hk hkH_top hA,
      opNorm_sq_l2MinimalNormExtOp sys hk hA,
      inf_norm_sq_l2MinimalNormExtOp sys hk hA,
      fun {θ} hθ ↦ ⟨interpMinimalNormExtOp sys hk hkH_top hA hθ,
        interpMinimalNormExtOp_toLp sys hk hkH_top hA hθ,
        norm_interpMinimalNormExtOp_le sys hk hkH_top hA hθ⟩⟩⟩
  · rwa [extFourierFun_def] at hξ
  · dsimp only [l2ExtFourierFun] at hξ
    exact hξ

/-- Unconditional non-degenerate joint-hypothesis witness for `main_result_lca`: instantiates
`G = ℝ / ℤ` (`UnitAddCircle`), the nontrivial proper closed subgroup `H = {0, 1/2}` of order 2,
Haar measures `(volume, Measure.addHaar)`, and a non-constant cosine stationary kernel with
spectral density supported on `{1, χ₁, χ₁⁻¹}`. -/
theorem main_result_lca_nonvacuous_witness :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G)
      (_ : IsTopologicalAddGroup G) (_ : LocallyCompactSpace G) (_ : T2Space G)
      (_ : SigmaCompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (H : AddSubgroup G) (hH : IsClosed (H : Set G))
      (_ : MeasurableSpace (PontryaginDual (Multiplicative H)))
      (_ : BorelSpace (PontryaginDual (Multiplicative H)))
      (_ : MeasurableSpace (PontryaginDual (Multiplicative G)))
      (_ : BorelSpace (PontryaginDual (Multiplicative G)))
      (_ : SigmaCompactSpace (PontryaginDual (Multiplicative G)))
      (_ : MeasurableSpace
        (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup))
      (_ : BorelSpace
        (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup))
      (μG : Measure G) (_ : μG.IsAddHaarMeasure) (_ : μG.Regular)
      (μH : Measure H) (_ : μH.IsAddHaarMeasure) (_ : μH.Regular)
      (k : G → G → ℝ) (kHat : PontryaginDual (Multiplicative G) → ℝ),
      Nontrivial G ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧ (∃ x y, k x y ≠ k 0 0) ∧
      (∃ ξ₁ ξ₂, kHat ξ₁ ≠ kHat ξ₂) ∧
      ∃ (_ : IsStationaryKernel (canonicalSubgroupFourierDuality hH μG μH).systemG k kHat)
        (_ : MemLp (restrictedSpectralDensity (canonicalSubgroupFourierDuality hH μG μH) kHat) ⊤
          (canonicalSubgroupFourierDuality hH μG μH).systemH.μDual),
        MemLp (spectralExtensionRatio (canonicalSubgroupFourierDuality hH μG μH) kHat) ⊤
          (canonicalSubgroupFourierDuality hH μG μH).systemH.μDual ∧
        ∃ M : Lp ℝ 2 (canonicalSubgroupFourierDuality hH μG μH).systemH.μA →L[ℝ]
            Lp ℝ 2 (canonicalSubgroupFourierDuality hH μG μH).systemG.μA,
          ‖M‖ ^ 2 = essSup
            (spectralExtensionRatio (canonicalSubgroupFourierDuality hH μG μH) kHat)
            (canonicalSubgroupFourierDuality hH μG μH).systemH.μDual := by
  classical
  let a : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    have h1 : (n : ℝ) = 1 / 2 := by simpa using hn
    have hlt0 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have hlt1 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have ha_two : (2 : ℤ) • a = 0 := by
    change (2 : ℤ) • ((1 / 2 : ℝ) : UnitAddCircle) = 0
    rw [← QuotientAddGroup.mk_zsmul]
    norm_num [AddCircle.coe_eq_zero_iff]
  let H : AddSubgroup UnitAddCircle := AddSubgroup.zmultiples a
  have hH_set : (H : Set UnitAddCircle) = {0, a} := by
    ext x
    simp only [SetLike.mem_coe, H, AddSubgroup.mem_zmultiples_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, rfl⟩
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [← two_mul, mul_zsmul, zsmul_comm a m 2, ha_two, zsmul_zero]
      · right
        rw [add_zsmul, one_zsmul, mul_zsmul, zsmul_comm a m 2, ha_two, zsmul_zero, zero_add]
    · rintro (rfl | rfl)
      · exact ⟨0, zero_zsmul a⟩
      · exact ⟨1, one_zsmul a⟩
  have hH_fin : Set.Finite (H : Set UnitAddCircle) := by
    rw [hH_set]
    exact (Set.finite_singleton a).insert 0
  have hH : IsClosed (H : Set UnitAddCircle) := hH_fin.isClosed
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    have ha_mem : a ∈ H := AddSubgroup.mem_zmultiples a
    rw [hbot, AddSubgroup.mem_bot] at ha_mem
    exact ha_ne ha_mem
  let b : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have hb_two : (2 : ℤ) • b = a := by
    change (2 : ℤ) • ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle)
    rw [← QuotientAddGroup.mk_zsmul]
    norm_num
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hb_mem : b ∈ H := htop ▸ AddSubgroup.mem_top b
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hb_mem
    have h0 : (2 : ℤ) • b = 0 := by
      rw [← hn, zsmul_comm, ha_two, zsmul_zero]
    rw [hb_two] at h0
    exact ha_ne h0
  have _ : Finite H := hH_fin.to_subtype
  have _ : DiscreteTopology H := inferInstance
  have _ : MeasurableSingletonClass H := inferInstance
  let _ : MeasurableSpace (PontryaginDual (Multiplicative H)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative H)) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle)) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle)) := ⟨rfl⟩
  have _ : SigmaCompactSpace (PontryaginDual (Multiplicative UnitAddCircle)) :=
    sigmaCompactSpace_pontryaginDual_of_secondCountable UnitAddCircle
  let _ : MeasurableSpace (PontryaginDual (Multiplicative UnitAddCircle) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative UnitAddCircle) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) := ⟨rfl⟩
  let μG : Measure UnitAddCircle := volume
  let μH : Measure H := Measure.addHaar
  have _ : μG.IsAddHaarMeasure := inferInstance
  have _ : μG.Regular := inferInstance
  have _ : μH.IsAddHaarMeasure := inferInstance
  have _ : μH.Regular := inferInstance
  let χ₁ : PontryaginDual (Multiplicative UnitAddCircle) :=
    { toFun := fun z ↦ AddCircle.toCircle z.toAdd
      map_one' := by simp [AddCircle.toCircle_zero]
      map_mul' := fun x y ↦ by simp [AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp continuous_toAdd }
  have hχ₁_b : (χ₁ (Multiplicative.ofAdd b) : ℂ) = Complex.I := by
    have h1 : (χ₁ (Multiplicative.ofAdd b) : ℂ) = fourier (1 : ℤ) b := by
      change (AddCircle.toCircle b : ℂ) = fourier (1 : ℤ) b
      simp [fourier_apply]
    rw [h1, show b = ((1 / 4 : ℝ) : UnitAddCircle) from rfl, fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 4 : ℝ) / ↑(1 : ℝ) =
        (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]
  have hχ₁_ne_one : χ₁ ≠ 1 := by
    intro h1
    have hval : (χ₁ (Multiplicative.ofAdd b) : ℂ) = 1 := by simp [h1]
    rw [hχ₁_b] at hval
    have him := congrArg Complex.im hval
    simp at him
  have hχ₁_ne_inv : χ₁ ≠ χ₁⁻¹ := by
    intro hinv
    have hval : (χ₁ (Multiplicative.ofAdd b) : ℂ) = (χ₁⁻¹ (Multiplicative.ofAdd b) : ℂ) := by
      rw [← hinv]
    rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, hχ₁_b, Complex.conj_I] at hval
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination hval
    simp [Complex.I_ne_zero] at h2
  have hχ₁_inv_ne_one : χ₁⁻¹ ≠ 1 := by
    intro h1
    apply hχ₁_ne_one
    simpa using congrArg Inv.inv h1
  let kHat : PontryaginDual (Multiplicative UnitAddCircle) → ℝ :=
    fun ξ ↦ if ξ = 1 then 1 else if ξ = χ₁ ∨ ξ = χ₁⁻¹ then 1 / 2 else 0
  have hkHat_eq_ind : kHat =
      ({1} : Set _).indicator (fun _ ↦ (1 : ℝ)) +
        ({χ₁} : Set _).indicator (fun _ ↦ 1 / 2) +
        ({χ₁⁻¹} : Set _).indicator (fun _ ↦ 1 / 2) := by
    ext ξ
    simp only [kHat, Pi.add_apply]
    by_cases h1 : ξ = 1
    · subst h1
      simp [hχ₁_ne_one.symm, hχ₁_inv_ne_one.symm]
    · by_cases h2 : ξ = χ₁
      · subst h2
        simp [hχ₁_ne_one, hχ₁_ne_inv]
      · by_cases h3 : ξ = χ₁⁻¹
        · subst h3
          simp [hχ₁_inv_ne_one, hχ₁_ne_inv.symm]
        · simp [h1, h2, h3]
  let sys := canonicalSubgroupFourierDuality hH μG μH
  have _ : DiscreteTopology (PontryaginDual (Multiplicative UnitAddCircle)) := inferInstance
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative UnitAddCircle)) :=
    inferInstance
  have _ : sys.systemG.μDual.IsHaarMeasure := sys.systemG.instHaarDual
  have hμ_sing (η : PontryaginDual (Multiplicative UnitAddCircle)) :
      sys.systemG.μDual {η} = sys.systemG.μDual {1} := by
    have hpre : (fun x ↦ η * x) ⁻¹' {η} = ({1} : Set _) := by
      ext x
      simp
    rw [← hpre, MeasureTheory.measure_preimage_mul]
  have hμ_pos : 0 < sys.systemG.μDual {1} := isOpen_discrete {1} |>.measure_pos _ ⟨1, rfl⟩
  have hμ_lt : sys.systemG.μDual {1} < ⊤ := isCompact_singleton.measure_lt_top
  let c : ℝ := (sys.systemG.μDual {1}).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  have hk1 : MemLp kHat 1 sys.systemG.μDual := by
    rw [memLp_one_iff_integrable, hkHat_eq_ind]
    have hi (η : PontryaginDual (Multiplicative UnitAddCircle)) (v : ℝ) :
        Integrable (({η} : Set _).indicator (fun _ ↦ v)) sys.systemG.μDual :=
      (integrable_indicator_iff (measurableSet_singleton η)).mpr
        (integrableOn_const (hs := (hμ_sing η ▸ hμ_lt).ne))
    exact ((hi 1 1).add (hi χ₁ (1 / 2))).add (hi χ₁⁻¹ (1 / 2))
  have hktop : MemLp kHat ⊤ sys.systemG.μDual := by
    refine memLp_top_of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable 1
      (.of_forall fun ξ ↦ ?_)
    change ‖kHat ξ‖ ≤ 1
    dsimp only [kHat]
    split_ifs <;> norm_num
  have hknn : 0 ≤ᵐ[sys.systemG.μDual] kHat := .of_forall fun ξ ↦ by
    change 0 ≤ kHat ξ
    dsimp only [kHat]
    split_ifs <;> norm_num
  let k : UnitAddCircle → UnitAddCircle → ℝ :=
    fun x y ↦ c * (1 + (χ₁ (Multiplicative.ofAdd (x - y)) : ℂ).re)
  have hkint : ∀ x y : UnitAddCircle,
      (k x y : ℂ) =
        ∫ ξ, (kHat ξ : ℂ) * (ξ (Multiplicative.ofAdd (x - y)) : ℂ) ∂sys.systemG.μDual := by
    intro x y
    let z := x - y
    let f₁ : PontryaginDual (Multiplicative UnitAddCircle) → ℂ :=
      ({1} : Set _).indicator fun ξ ↦ (1 : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ)
    let f₂ : PontryaginDual (Multiplicative UnitAddCircle) → ℂ :=
      ({χ₁} : Set _).indicator fun ξ ↦ (1 / 2 : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ)
    let f₃ : PontryaginDual (Multiplicative UnitAddCircle) → ℂ :=
      ({χ₁⁻¹} : Set _).indicator fun ξ ↦ (1 / 2 : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ)
    have hsplit : ∀ ξ : PontryaginDual (Multiplicative UnitAddCircle),
        (kHat ξ : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ) = (f₁ ξ + f₂ ξ) + f₃ ξ := by
      intro ξ
      simp only [f₁, f₂, f₃, kHat, Set.indicator_apply, Set.mem_singleton_iff]
      by_cases h1 : ξ = 1
      · subst h1; simp [hχ₁_ne_one.symm, hχ₁_inv_ne_one.symm]
      · by_cases h2 : ξ = χ₁
        · subst h2; simp [hχ₁_ne_one, hχ₁_ne_inv]
        · by_cases h3 : ξ = χ₁⁻¹
          · subst h3; simp [hχ₁_inv_ne_one, hχ₁_ne_inv.symm]
          · simp [h1, h2, h3]
    have hi (η : PontryaginDual (Multiplicative UnitAddCircle)) (v : ℂ) :
        Integrable (({η} : Set _).indicator (fun ξ ↦ v * (ξ (Multiplicative.ofAdd z) : ℂ)))
          sys.systemG.μDual := by
      rw [integrable_indicator_iff (measurableSet_singleton η)]
      exact (Continuous.continuousOn (continuous_const.mul
        (TauCeti.PontryaginDual.continuous_coe_eval_const
          (Multiplicative.ofAdd z)))).integrableOn_compact isCompact_singleton
    have hf₁ : Integrable f₁ sys.systemG.μDual := hi 1 1
    have hf₂ : Integrable f₂ sys.systemG.μDual := hi χ₁ (1 / 2)
    have hf₃ : Integrable f₃ sys.systemG.μDual := hi χ₁⁻¹ (1 / 2)
    have hf₁₂ : Integrable (fun ξ ↦ f₁ ξ + f₂ ξ) sys.systemG.μDual := hf₁.add hf₂
    have hint_add : ∫ ξ, (f₁ ξ + f₂ ξ) + f₃ ξ ∂sys.systemG.μDual =
        (∫ ξ, f₁ ξ ∂sys.systemG.μDual + ∫ ξ, f₂ ξ ∂sys.systemG.μDual) +
          ∫ ξ, f₃ ξ ∂sys.systemG.μDual := by
      rw [integral_add hf₁₂ hf₃, integral_add hf₁ hf₂]
    change (k x y : ℂ) = ∫ ξ, (kHat ξ : ℂ) * (ξ (Multiplicative.ofAdd z) : ℂ) ∂sys.systemG.μDual
    rw [integral_congr_ae (.of_forall hsplit), hint_add]
    have hs (η : PontryaginDual (Multiplicative UnitAddCircle)) (v : ℂ) :
        ∫ ξ, ({η} : Set _).indicator (fun ξ ↦ v * (ξ (Multiplicative.ofAdd z) : ℂ)) ξ
          ∂sys.systemG.μDual = (c : ℂ) * (v * (η (Multiplicative.ofAdd z) : ℂ)) := by
      have heq_ind : ({η} : Set _).indicator (fun ξ ↦ v * (ξ (Multiplicative.ofAdd z) : ℂ)) =
          ({η} : Set _).indicator (fun _ ↦ v * (η (Multiplicative.ofAdd z) : ℂ)) := by
        ext ξ
        by_cases h : ξ = η <;> simp [h]
      rw [heq_ind, integral_indicator_const _ (measurableSet_singleton η),
        Measure.real_def, hμ_sing η]
      change c • (v * (η (Multiplicative.ofAdd z) : ℂ)) = _
      rw [Complex.real_smul]
    change (k x y : ℂ) =
      (∫ ξ, f₁ ξ ∂sys.systemG.μDual + ∫ ξ, f₂ ξ ∂sys.systemG.μDual) +
        ∫ ξ, f₃ ξ ∂sys.systemG.μDual
    rw [hs 1 1, hs χ₁ (1 / 2), hs χ₁⁻¹ (1 / 2)]
    have h1 : ((1 : PontryaginDual (Multiplicative UnitAddCircle))
        (Multiplicative.ofAdd z) : ℂ) = 1 := by
      simp
    have hinv : (χ₁⁻¹ (Multiplicative.ofAdd z) : ℂ) = star (χ₁ (Multiplicative.ofAdd z) : ℂ) := by
      rw [PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, RCLike.star_def]
    rw [h1, hinv, mul_one]
    let w : ℂ := (χ₁ (Multiplicative.ofAdd z) : ℂ)
    change ((c * (1 + w.re) : ℝ) : ℂ) =
      (c : ℂ) * 1 + (c : ℂ) * (1 / 2 * w) + (c : ℂ) * (1 / 2 * star w)
    apply Complex.ext <;> simp; ring
  have hk : IsStationaryKernel sys.systemG k kHat :=
    IsStationaryKernel.ofSpectralIntegral hk1 hktop hknn hkint
  have _ : Finite (PontryaginDual (Multiplicative H)) := by
    let f : PontryaginDual (Multiplicative H) → ({1, -1} : Set Circle) := fun ψ ↦
      ⟨ψ (Multiplicative.ofAdd ⟨a, AddSubgroup.mem_zmultiples a⟩), by
        have hsq : ψ (Multiplicative.ofAdd ⟨a, AddSubgroup.mem_zmultiples a⟩) *
            ψ (Multiplicative.ofAdd ⟨a, AddSubgroup.mem_zmultiples a⟩) = 1 := by
          rw [← map_mul, ← ofAdd_add]
          have ha2 : (⟨a, AddSubgroup.mem_zmultiples a⟩ +
              ⟨a, AddSubgroup.mem_zmultiples a⟩ : H) = 0 := by
            ext; simpa [two_zsmul] using ha_two
          rw [ha2, ofAdd_zero, map_one]
        have hsqC : (ψ (Multiplicative.ofAdd ⟨a, AddSubgroup.mem_zmultiples a⟩) : ℂ) ^ 2 = 1 := by
          rw [sq, ← Circle.coe_mul, hsq, Circle.coe_one]
        rcases sq_eq_one_iff.mp hsqC with h1 | hm1
        · left; exact Subtype.ext h1
        · right; exact Subtype.ext hm1⟩
    have hf_inj : Function.Injective f := by
      intro ψ₁ ψ₂ heq
      refine PontryaginDual.ext fun z ↦ ?_
      have hx' : (z.toAdd : UnitAddCircle) ∈ ({0, a} : Set UnitAddCircle) := hH_set ▸ z.toAdd.2
      rcases hx' with h0 | ha
      · have hz0 : z = 1 := by ext; exact h0
        rw [hz0, map_one, map_one]
      · have hza : z = Multiplicative.ofAdd ⟨a, AddSubgroup.mem_zmultiples a⟩ := by
          ext; exact ha
        rw [hza]
        exact congrArg Subtype.val heq
    have _ : Finite ({1, -1} : Set Circle) :=
      ((Set.finite_singleton (-1 : Circle)).insert 1).to_subtype
    exact Finite.of_injective f hf_inj
  have _ : Finite (PontryaginDual (Multiplicative UnitAddCircle) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) :=
    (quotientAnnihilatorEquivSubgroupDual hH).toEquiv.finite_iff.mpr inferInstance
  have _ : DiscreteTopology (PontryaginDual (Multiplicative UnitAddCircle) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) :=
    discreteTopology_iff_forall_isOpen.mpr fun _ ↦
      (quotientAnnihilatorEquivSubgroupDual hH).toHomeomorph.isOpen_image.mp (isOpen_discrete _)
  have hkH_top : MemLp (restrictedSpectralDensity sys kHat) ⊤ sys.systemH.μDual := by
    obtain ⟨C, hC⟩ := Finite.exists_le (fun ξH ↦ ‖restrictedSpectralDensity sys kHat ξH‖)
    exact memLp_top_of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable
      C (.of_forall hC)
  have hA : MemLp (spectralExtensionRatio sys kHat) ⊤ sys.systemH.μDual := by
    obtain ⟨C, hC⟩ := Finite.exists_le (fun ξH ↦ ‖spectralExtensionRatio sys kHat ξH‖)
    exact memLp_top_of_bound continuous_of_discreteTopology.measurable.aestronglyMeasurable
      C (.of_forall hC)
  obtain ⟨-, -, hL2⟩ := main_result_lca hH μG μH hk hkH_top
  obtain ⟨M, -, -, -, hMnorm, -, -⟩ := hL2 hA
  have hk_nonconst : k b 0 ≠ k 0 0 := by
    have h0 : k 0 0 = 2 * c := by
      simp only [k, sub_self, ofAdd_zero, map_one, Circle.coe_one, Complex.one_re]
      ring
    have hb0 : k b 0 = c := by
      simp only [k, sub_zero, hχ₁_b, Complex.I_re, add_zero, mul_one]
    rw [hb0, h0]
    linarith
  have hkHat_nonconst : kHat 1 ≠ kHat χ₁ := by
    simp [kHat, hχ₁_ne_one]
  exact ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, H, hH, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μG, inferInstance,
    inferInstance, μH, inferInstance, inferInstance, k, kHat, ⟨0, b, fun h ↦ by
      have h2 : (2 : ℤ) • (0 : UnitAddCircle) = (2 : ℤ) • b := congrArg ((2 : ℤ) • ·) h
      rw [smul_zero, hb_two] at h2
      exact ha_ne h2.symm⟩, hH_ne_bot, hH_ne_top, ⟨b, 0, hk_nonconst⟩, ⟨1, χ₁, hkHat_nonconst⟩,
    hk, hkH_top, hA, M, hMnorm⟩

end PureLCA

end Papers.arxiv_2608_04853
