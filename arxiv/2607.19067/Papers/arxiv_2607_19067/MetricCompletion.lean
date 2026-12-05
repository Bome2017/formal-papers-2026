module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Papers.arxiv_2607_19067.Defs

/-!
# Metric Completion of the Half-Line Test Core

This module establishes the density of the shift-difference test image `Δ 𝓓₀` in `L²(ℝ₊)` and
constructs the Hilbert-space completion `H̃_{η₀}` of `(𝓓₀, ‖Δ ·‖_{L²(ℝ₊)})` together with its
canonical unitary identification `Δ̄ : H̃_{η₀} ≃ₗᵢ[ℂ] L²(ℝ₊)` for `arXiv:2607.19067v1`.

## Main declarations

* `Papers.«arxiv-2607.19067».ae_zero_of_ae_periodic_one`,
  `Papers.«arxiv-2607.19067».ker_shiftDiff_adjoint`,
  `Papers.«arxiv-2607.19067».denseRange_shiftDiff`,
  `Papers.«arxiv-2607.19067».deltaTestSubmodule`,
  `Papers.«arxiv-2607.19067».dense_deltaTestSubmodule`: vanishing of one-periodic `L²(ℝ₊)`
  functions, triviality of `ker Δ†`, and density of `Δ 𝓓₀` in `L²(ℝ₊)`.
* `Papers.«arxiv-2607.19067».BbmCore`, `Papers.«arxiv-2607.19067».BbmCompletion`,
  `Papers.«arxiv-2607.19067».coreShiftDiffIsometry`,
  `Papers.«arxiv-2607.19067».completedShiftDiff`: the `η₀`-normed test core, its Hilbert
  completion `H̃_{η₀}`, and the unitary extension `Δ̄ : H̃_{η₀} ≃ₗᵢ[ℂ] L²(ℝ₊)`.

## Source correspondence

* Lemma S5 (`supp.tex` `lem:S-density`; `main.tex` eqs. (185)--(192)):
  `ae_zero_of_ae_periodic_one`, `ker_shiftDiff_adjoint`, `denseRange_shiftDiff`,
  `deltaTestSubmodule`, `dense_deltaTestSubmodule`.
* Theorem S6 (`supp.tex` `thm:S-completion`, `eq:S-eta-norm`; `main.tex` `eq:eta-norm`,
  `eq:unitary-delta`): `BbmCore`, `BbmCompletion`, `coreShiftDiffIsometry`, `completedShiftDiff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology

/-! ### Density of `Δ 𝓓₀` and unitary completion isomorphism -/

/-- Any function in `L²(ℝ₊)` that is one-periodic almost everywhere on `(0, ∞)` vanishes in
`L²(ℝ₊)`. -/
theorem ae_zero_of_ae_periodic_one (g : HalfLineL2)
    (hper : ∀ᵐ x ∂halfLineMeasure, (g : ℝ → ℂ) (x + 1) = (g : ℝ → ℂ) x) : g = 0 := by
  have hper_vol : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → (g : ℝ → ℂ) (x + 1) = (g : ℝ → ℂ) x :=
    ae_halfLineMeasure_iff.1 hper
  have hper_nat : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
      (g : ℝ → ℂ) (x + n) = (g : ℝ → ℂ) x := by
    intro n
    induction n with
    | zero =>
      filter_upwards with x _
      simp
    | succ n ih =>
      have hshift : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x + (n : ℝ) →
          (g : ℝ → ℂ) (x + (n : ℝ) + 1) = (g : ℝ → ℂ) (x + (n : ℝ)) :=
        (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving.ae hper_vol
      filter_upwards [ih, hshift] with x hx1 hx2 hxpos
      have hxpos' : 0 < x + (n : ℝ) := by positivity
      push_cast
      rw [← add_assoc, hx2 hxpos', hx1 hxpos]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ‖(g : ℝ → ℂ) x‖ₑ ^ 2
  have hIoc_eq (n : ℕ) : ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), f x =
      ∫⁻ x in Set.Ioc (0 : ℝ) 1, f x := by
    have hpre : (fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' Set.Ioc (n : ℝ) (n + 1) = Set.Ioc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← (measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight (n : ℝ)).measurableEmbedding f (Set.Ioc (n : ℝ) (n + 1)), hpre]
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
    filter_upwards [hper_nat n] with x hx hxmem
    dsimp only [f]
    rw [hx hxmem.1]
  have hfin : ∫⁻ x, f x ∂halfLineMeasure ≠ ⊤ := by
    have hlt := (Lp.memLp g).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g)] at hlt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, one_div] at hlt
    intro htop
    dsimp only [f] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have hc0 : ∫⁻ x in Set.Ioc (0 : ℝ) 1, f x = 0 := by
    by_contra hc
    set c := ∫⁻ x in Set.Ioc (0 : ℝ) 1, f x
    have hdisj : PairwiseDisjoint (Set.univ : Set ℕ)
        (fun n : ℕ ↦ Set.Ioc (n : ℝ) (n + 1)) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_iff]
      rintro x ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith
      · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        linarith
    have hbound (N : ℕ) : (N : ℝ≥0∞) * c ≤ ∫⁻ x, f x ∂halfLineMeasure := by
      have hsum : (N : ℝ≥0∞) * c =
          ∑ n ∈ Finset.range N, ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), f x := by
        simp [hIoc_eq, c]
      rw [hsum, ← lintegral_biUnion_finset (hdisj.subset (Set.subset_univ _))
        (fun _ _ ↦ measurableSet_Ioc), halfLineMeasure_def]
      refine lintegral_mono_set ?_
      rintro x hx
      simp only [Set.mem_iUnion, Finset.mem_range] at hx
      rcases hx with ⟨n, _, hxn, _⟩
      exact Set.mem_Ioi.2 (lt_of_le_of_lt (Nat.cast_nonneg n) hxn)
    have hc_top : c ≠ ⊤ := ne_top_of_le_ne_top hfin (by simpa using hbound 1)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hfin hc)
    have hlt : ∫⁻ x, f x ∂halfLineMeasure < (N : ℝ≥0∞) * c :=
      (ENNReal.div_lt_iff (Or.inl hc) (Or.inl hc_top)).1 hN
    exact not_le_of_gt hlt (hbound N)
  have hcover : Set.Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Set.Ioc (n : ℝ) (n + 1) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    refine Set.mem_iUnion.2 ⟨⌈x⌉₊ - 1, ?_, ?_⟩
    · have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 hx
      have hlt : ⌈x⌉₊ - 1 < ⌈x⌉₊ := Nat.sub_lt h1 zero_lt_one
      exact Nat.lt_ceil.1 hlt
    · have h1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 hx
      calc
        x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
        _ = ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel h1).symm
  have htot : ∫⁻ x, f x ∂halfLineMeasure = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc
      ∫⁻ x, f x ∂halfLineMeasure = ∫⁻ x in Set.Ioi (0 : ℝ), f x := by rw [halfLineMeasure_def]
      _ ≤ ∫⁻ x in ⋃ n : ℕ, Set.Ioc (n : ℝ) (n + 1), f x := lintegral_mono_set hcover
      _ ≤ ∑' n : ℕ, ∫⁻ x in Set.Ioc (n : ℝ) (n + 1), f x := lintegral_iUnion_le _ _
      _ = 0 := by simp [hIoc_eq, hc0]
  have hf_ae : f =ᵐ[halfLineMeasure] 0 :=
    (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable g).eNorm.pow_const 2)).1 htot
  rw [Lp.ext_iff]
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 halfLineMeasure).symm
  filter_upwards [hf_ae] with x hx
  simpa [f] using hx

/-- The adjoint `Δ†` of the shift-difference operator has trivial kernel in `L²(ℝ₊)`. -/
theorem ker_shiftDiff_adjoint : LinearMap.ker shiftDiff.adjoint.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hg
  refine ae_zero_of_ae_periodic_one g ?_
  have hae : (shiftDiff.adjoint g : ℝ → ℂ) =ᵐ[halfLineMeasure] 0 := by
    rw [hg]
    exact Lp.coeFn_zero ℂ 2 halfLineMeasure
  filter_upwards [coeFn_shiftDiff_adjoint g, hae] with x hx1 hx2
  rw [hx1, Pi.zero_apply, sub_eq_zero] at hx2
  exact hx2.symm

/-- The shift-difference operator `Δ = I - Ŝ` has dense range in `L²(ℝ₊)`. -/
theorem denseRange_shiftDiff : DenseRange shiftDiff := by
  let K : Submodule ℂ HalfLineL2 := LinearMap.range shiftDiff.toLinearMap
  have horth : K.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.orthogonal_closure]
    exact (ContinuousLinearMap.orthogonal_range shiftDiff).trans ker_shiftDiff_adjoint
  have htop : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal K.topologicalClosure, horth,
      Submodule.bot_orthogonal_eq_top]
  intro u
  have hu : u ∈ K.topologicalClosure := by rw [htop]; trivial
  exact Submodule.topologicalClosure_coe K ▸ hu

/-- The image subspace `Δ 𝓓₀ ⊆ L²(ℝ₊)` of smooth compactly supported test functions under `Δ`. -/
def deltaTestSubmodule : Submodule ℂ HalfLineL2 :=
  testDomainSubmodule.map shiftDiff.toLinearMap

theorem deltaTestSubmodule_def :
    deltaTestSubmodule = testDomainSubmodule.map shiftDiff.toLinearMap :=
  (rfl)

@[simp]
theorem mem_deltaTestSubmodule_iff {v : HalfLineL2} :
    v ∈ deltaTestSubmodule ↔ ∃ ψ : TestDomain, shiftDiff (testDomainToL2 ψ) = v := by
  simp only [deltaTestSubmodule_def, Submodule.mem_map, mem_testDomainSubmodule_iff,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨u, ⟨ψ, rfl⟩, rfl⟩
    exact ⟨ψ, rfl⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨testDomainToL2 ψ, ⟨ψ, rfl⟩, rfl⟩

/-- `Δ 𝓓₀` is a `ℂ`-subspace of `𝓓₀`. -/
theorem le_testDomainSubmodule_deltaTestSubmodule :
    deltaTestSubmodule ≤ testDomainSubmodule := by
  rintro v ⟨u, hu, rfl⟩
  exact shiftDiff_mem_testDomainSubmodule hu

/-- The shift-difference test image `Δ 𝓓₀` is dense in `L²(ℝ₊)`. -/
theorem dense_deltaTestSubmodule : Dense (deltaTestSubmodule : Set HalfLineL2) := by
  have hset : (deltaTestSubmodule : Set HalfLineL2) = Set.range (shiftDiff ∘ testDomainToL2) := by
    ext v
    simp [Set.mem_range]
  rw [hset]
  exact denseRange_shiftDiff.comp denseRange_testDomainToL2 shiftDiff.continuous

/-! ### Metric core `BbmCore` and Hilbert completion `BbmCompletion` -/

/-- Normed additive group structure on `BbmCore` with `‖c‖ = ‖Δ c‖_{L²(ℝ₊)}`. -/
instance instNormedAddCommGroupBbmCore : NormedAddCommGroup BbmCore where
  add a b := ⟨a.toTestDomain + b.toTestDomain⟩
  zero := ⟨0⟩
  neg a := ⟨-a.toTestDomain⟩
  sub a b := ⟨a.toTestDomain - b.toTestDomain⟩
  nsmul n a := ⟨n • a.toTestDomain⟩
  zsmul n a := ⟨n • a.toTestDomain⟩
  add_assoc a b c := BbmCore.ext (add_assoc _ _ _)
  zero_add a := BbmCore.ext (zero_add _)
  add_zero a := BbmCore.ext (add_zero _)
  nsmul_zero a := BbmCore.ext (zero_nsmul _)
  nsmul_succ n a := BbmCore.ext (succ_nsmul _ _)
  sub_eq_add_neg a b := BbmCore.ext (sub_eq_add_neg _ _)
  zsmul_zero' a := BbmCore.ext (zero_zsmul _)
  zsmul_succ' n a := BbmCore.ext (SubNegMonoid.zsmul_succ' n a.toTestDomain)
  zsmul_neg' n a := BbmCore.ext (SubNegMonoid.zsmul_neg' n a.toTestDomain)
  neg_add_cancel a := BbmCore.ext (neg_add_cancel _)
  add_comm a b := BbmCore.ext (add_comm _ _)
  norm c := ‖shiftDiff (testDomainToL2 c.toTestDomain)‖
  dist a b := dist (shiftDiff (testDomainToL2 a.toTestDomain))
    (shiftDiff (testDomainToL2 b.toTestDomain))
  dist_self a := dist_self _
  dist_comm a b := dist_comm _ _
  dist_triangle a b c := dist_triangle _ _ _
  eq_of_dist_eq_zero {a b} h :=
    BbmCore.ext (testDomainToL2_injective (shiftDiff_injective (eq_of_dist_eq_zero h)))
  dist_eq a b := by
    change dist (shiftDiff (testDomainToL2 a.toTestDomain))
      (shiftDiff (testDomainToL2 b.toTestDomain)) =
      ‖shiftDiff (testDomainToL2 (-a.toTestDomain + b.toTestDomain))‖
    rw [map_add, map_neg, map_add, map_neg, dist_eq_norm_neg_add]

/-- Pre-Hilbert `η₀`-inner product structure on `BbmCore` induced by `Δ : 𝓓₀ → L²(ℝ₊)`. -/
instance instInnerProductSpaceBbmCore : InnerProductSpace ℂ BbmCore where
  smul c a := ⟨c • a.toTestDomain⟩
  one_smul a := BbmCore.ext (one_smul ℂ a.toTestDomain)
  mul_smul c d a := BbmCore.ext (mul_smul c d a.toTestDomain)
  smul_zero c := BbmCore.ext (smul_zero c)
  smul_add c a b := BbmCore.ext (smul_add c a.toTestDomain b.toTestDomain)
  add_smul c d a := BbmCore.ext (add_smul c d a.toTestDomain)
  zero_smul a := BbmCore.ext (zero_smul ℂ a.toTestDomain)
  norm_smul_le c a := by
    change ‖shiftDiff (testDomainToL2 (c • a.toTestDomain))‖ ≤
      ‖c‖ * ‖shiftDiff (testDomainToL2 a.toTestDomain)‖
    rw [map_smul, map_smul, norm_smul]
  inner a b := ⟪shiftDiff (testDomainToL2 a.toTestDomain),
    shiftDiff (testDomainToL2 b.toTestDomain)⟫_ℂ
  norm_sq_eq_re_inner a := norm_sq_eq_re_inner (shiftDiff (testDomainToL2 a.toTestDomain))
  conj_inner_symm a b := inner_conj_symm _ _
  add_left a b c := by
    change ⟪shiftDiff (testDomainToL2 (a.toTestDomain + b.toTestDomain)), _⟫_ℂ = _
    rw [map_add, map_add, inner_add_left]
  smul_left a b c := by
    change ⟪shiftDiff (testDomainToL2 (c • a.toTestDomain)), _⟫_ℂ = _
    rw [map_smul, map_smul, inner_smul_left]

@[simp] theorem BbmCore.toTestDomain_zero : (0 : BbmCore).toTestDomain = 0 := (rfl)
@[simp] theorem BbmCore.ofTestDomain_zero : BbmCore.ofTestDomain 0 = 0 := (rfl)

@[simp]
theorem BbmCore.toTestDomain_add (a b : BbmCore) :
    (a + b).toTestDomain = a.toTestDomain + b.toTestDomain := (rfl)

@[simp]
theorem BbmCore.ofTestDomain_add (φ ψ : TestDomain) :
    BbmCore.ofTestDomain (φ + ψ) = BbmCore.ofTestDomain φ + BbmCore.ofTestDomain ψ := (rfl)

@[simp]
theorem BbmCore.toTestDomain_neg (a : BbmCore) :
    (-a).toTestDomain = -a.toTestDomain := (rfl)

@[simp]
theorem BbmCore.ofTestDomain_neg (φ : TestDomain) :
    BbmCore.ofTestDomain (-φ) = -BbmCore.ofTestDomain φ := (rfl)

@[simp]
theorem BbmCore.toTestDomain_sub (a b : BbmCore) :
    (a - b).toTestDomain = a.toTestDomain - b.toTestDomain := (rfl)

@[simp]
theorem BbmCore.ofTestDomain_sub (φ ψ : TestDomain) :
    BbmCore.ofTestDomain (φ - ψ) = BbmCore.ofTestDomain φ - BbmCore.ofTestDomain ψ := (rfl)

@[simp]
theorem BbmCore.toTestDomain_smul (c : ℂ) (a : BbmCore) :
    (c • a).toTestDomain = c • a.toTestDomain := (rfl)

@[simp]
theorem BbmCore.ofTestDomain_smul (c : ℂ) (φ : TestDomain) :
    BbmCore.ofTestDomain (c • φ) = c • BbmCore.ofTestDomain φ := (rfl)

theorem BbmCore.norm_def (c : BbmCore) :
    ‖c‖ = ‖shiftDiff (testDomainToL2 c.toTestDomain)‖ :=
  (rfl)

@[simp]
theorem BbmCore.norm_ofTestDomain (ψ : TestDomain) :
    ‖BbmCore.ofTestDomain ψ‖ = ‖shiftDiff (testDomainToL2 ψ)‖ :=
  (rfl)

theorem BbmCore.inner_def (c₁ c₂ : BbmCore) :
    ⟪c₁, c₂⟫_ℂ = ⟪shiftDiff (testDomainToL2 c₁.toTestDomain),
      shiftDiff (testDomainToL2 c₂.toTestDomain)⟫_ℂ :=
  (rfl)

@[simp]
theorem BbmCore.inner_ofTestDomain (φ ψ : TestDomain) :
    ⟪BbmCore.ofTestDomain φ, BbmCore.ofTestDomain ψ⟫_ℂ =
      ⟪shiftDiff (testDomainToL2 φ), shiftDiff (testDomainToL2 ψ)⟫_ℂ :=
  (rfl)

/-- Compatibility of the `BbmCore` inner product with the bounded metric operator `η₀ = Δ† Δ`. -/
theorem BbmCore.inner_eq_bbmMetricOp (c₁ c₂ : BbmCore) :
    ⟪c₁, c₂⟫_ℂ =
      ⟪testDomainToL2 c₁.toTestDomain, bbmMetricOp (testDomainToL2 c₂.toTestDomain)⟫_ℂ :=
  (inner_bbmMetricOp_eq_inner_shiftDiff _ _).symm

/-- Linear isometry `c ↦ Δ c` from the `η₀`-normed test core `BbmCore` into `L²(ℝ₊)`. -/
def coreShiftDiffIsometry : BbmCore →ₗᵢ[ℂ] HalfLineL2 where
  toFun c := shiftDiff (testDomainToL2 c.toTestDomain)
  map_add' a b := by simp [map_add]
  map_smul' r a := by simp [map_smul]
  norm_map' _ := rfl

@[simp]
theorem coreShiftDiffIsometry_apply (c : BbmCore) :
    coreShiftDiffIsometry c = shiftDiff (testDomainToL2 c.toTestDomain) :=
  (rfl)

/-- `coreShiftDiffIsometry` has dense range `Δ 𝓓₀` in `L²(ℝ₊)`. -/
theorem denseRange_coreShiftDiffIsometry : DenseRange coreShiftDiffIsometry := by
  have hrange : Set.range coreShiftDiffIsometry = (deltaTestSubmodule : Set HalfLineL2) := by
    ext v
    simp only [Set.mem_range, coreShiftDiffIsometry_apply, SetLike.mem_coe,
      mem_deltaTestSubmodule_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.toTestDomain, hc⟩, fun ⟨ψ, hψ⟩ ↦ ⟨BbmCore.ofTestDomain ψ, hψ⟩⟩
  rw [DenseRange, hrange]
  exact dense_deltaTestSubmodule

/-- `BbmCore` is nontrivial. -/
instance instNontrivialBbmCore : Nontrivial BbmCore := by
  obtain ⟨v, hv⟩ := exists_ne (0 : HalfLineL2)
  obtain ⟨c, hc⟩ := Metric.mem_closure_iff.1 (denseRange_coreShiftDiffIsometry v) (‖v‖ / 2)
    (half_pos (norm_pos_iff.2 hv))
  rcases hc with ⟨⟨x, rfl⟩, hdist⟩
  refine ⟨x, 0, fun hx0 ↦ ?_⟩
  rw [hx0, map_zero, dist_zero_right] at hdist
  linarith [norm_nonneg v]

/-- The Hilbert-space metric completion `H̃_{η₀}` of `C_c^∞(0, ∞)` with respect to the norm
`‖ψ‖_{η₀} = ‖Δ ψ‖_{L²(ℝ₊)}`. -/
abbrev BbmCompletion : Type :=
  UniformSpace.Completion BbmCore

/-- Unitary extension `Δ̄ : H̃_{η₀} ≃ₗᵢ[ℂ] L²(ℝ₊)` of the shift-difference map from `BbmCore` to
its metric completion. -/
def completedShiftDiff : BbmCompletion ≃ₗᵢ[ℂ] HalfLineL2 :=
  LinearIsometryEquiv.ofSurjective coreShiftDiffIsometry.fromCompletion <| by
    let F := coreShiftDiffIsometry.fromCompletion
    have hclosed : IsClosed (Set.range F) :=
      F.isometry.isUniformInducing.isComplete_range.isClosed
    have hsub : Set.range coreShiftDiffIsometry ⊆ Set.range F := by
      rintro _ ⟨c, rfl⟩
      exact ⟨(c : BbmCompletion), LinearIsometry.fromCompletion_apply_coe coreShiftDiffIsometry c⟩
    have hdense : Dense (Set.range F) := denseRange_coreShiftDiffIsometry.mono hsub
    rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]

/-- `BbmCompletion` is nontrivial. -/
instance instNontrivialBbmCompletion : Nontrivial BbmCompletion :=
  completedShiftDiff.toEquiv.symm.injective.nontrivial

@[simp]
theorem completedShiftDiff_coe (c : BbmCore) :
    completedShiftDiff (c : BbmCompletion) = shiftDiff (testDomainToL2 c.toTestDomain) := by
  change coreShiftDiffIsometry.fromCompletion (c : BbmCompletion) =
    shiftDiff (testDomainToL2 c.toTestDomain)
  rw [LinearIsometry.fromCompletion_apply_coe, coreShiftDiffIsometry_apply]

@[simp]
theorem completedShiftDiff_symm_shiftDiff (ψ : TestDomain) :
    completedShiftDiff.symm (shiftDiff (testDomainToL2 ψ)) =
      (BbmCore.ofTestDomain ψ : BbmCompletion) := by
  rw [LinearIsometryEquiv.symm_apply_eq, completedShiftDiff_coe]

end Papers.arxiv_2607_19067
