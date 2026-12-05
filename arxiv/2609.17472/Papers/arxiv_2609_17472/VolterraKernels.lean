module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Holder.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Volterra Kernels, Regularity Assumptions, and Continuous Representatives

Formalizes deterministic Volterra kernels, convolution kernels, regularity/approximation hypotheses
on `[0, ∞)`, and `L^p` slice continuity and representative lemmas on `[0, T]` (`arXiv:2609.17472v1`,
§§2.2, 3.2, App. A.1: `\label{def:volterra_kernel}`, `\label{rmk:conv_kernels}`,
`\label{eq:induced_conv_volterra_kernel}`, `\label{ass:assump_nonconv_kernels}`,
`\label{ass:assump_conv_kernels}`, `\label{ass:assu_noco_unif_xi}`, `\label{ass:assu_co_unif_xi}`,
`\label{lma:continuous_representative}`, `\label{lma:u_continuity_lemma}`,
`\label{lma:Lq_norm_of_increment_conv}`, `\label{lma:kernel_assumption_implications}`,
`\label{rmk:assumptions_implication_structure}`).
-/

@[expose] public section
namespace Papers.arxiv_2609_17472
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Interval
/-! ### Volterra simplex, Volterra kernels, and convolution kernels -/
/-- The Volterra simplex (triangle) `△J = {(t, s) ∈ J × J : s ≤ t}` over `J ⊆ ℝ`. -/
def volterraTriangle (J : Set ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ J ∧ p.2 ∈ J ∧ p.2 ≤ p.1}
/-- Membership characterization for `volterraTriangle J`. -/
@[simp, grind =] theorem mem_volterraTriangle_iff {J : Set ℝ} {p : ℝ × ℝ} : p ∈ volterraTriangle J ↔
  p.1 ∈ J ∧ p.2 ∈ J ∧ p.2 ≤ p.1 := Iff.rfl
/-- The Volterra simplex `△J` is contained in `J ×ˢ J`. -/
theorem volterraTriangle_subset_prod (J : Set ℝ) : volterraTriangle J ⊆ J ×ˢ J := fun _ hp ↦ ⟨hp.1,
  hp.2.1⟩
/-- The Volterra simplex `△J` is measurable whenever `J` is measurable. -/
theorem measurableSet_volterraTriangle {J : Set ℝ} (hJ : MeasurableSet J) : MeasurableSet
  (volterraTriangle J) := (hJ.preimage measurable_fst).inter ((hJ.preimage measurable_snd).inter
  (isClosed_le continuous_snd continuous_fst).measurableSet)
/-- A Borel measurable `κ : ℝ → ℝ → ℝ` vanishing almost everywhere on `(J ×ˢ J) \ △J`. -/
def IsVolterraKernel (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : Prop := Measurable (Function.uncurry κ) ∧ ∀ᵐ p
  ∂(volume.restrict ((J ×ˢ J) \ volterraTriangle J)), κ p.1 p.2 = 0
/-- Definitional characterization of `IsVolterraKernel`. -/
@[simp, grind =] theorem isVolterraKernel_iff {J : Set ℝ} {κ : ℝ → ℝ → ℝ} : IsVolterraKernel J κ ↔
  Measurable (Function.uncurry κ) ∧ ∀ᵐ p ∂(volume.restrict ((J ×ˢ J) \ volterraTriangle J)), κ p.1
  p.2 = 0 := Iff.rfl
/-- Restriction of a Volterra kernel on `J` to any subset `J' ⊆ J` remains a Volterra kernel. -/
theorem IsVolterraKernel.mono {J J' : Set ℝ} {κ : ℝ → ℝ → ℝ} (hsub : J' ⊆ J) (hκ : IsVolterraKernel
  J κ) : IsVolterraKernel J' κ := by
  refine ⟨hκ.1, ae_restrict_of_ae_restrict_of_subset (fun p hp ↦ ?_) hκ.2⟩
  exact ⟨⟨hsub hp.1.1, hsub hp.1.2⟩, fun h ↦ hp.2 ⟨hp.1.1, hp.1.2, h.2.2⟩⟩
/-- For a Volterra kernel `κ` on measurable `J`, a.e. `t ∈ J` has `κ t = 0` a.e. on `J ∩ (t, ∞)`. -/
theorem IsVolterraKernel.ae_eq_zero_above {J : Set ℝ} (hJ : MeasurableSet J) {κ : ℝ → ℝ → ℝ} (hκ :
  IsVolterraKernel J κ) : ∀ᵐ t ∂volume.restrict J, ∀ᵐ s ∂volume.restrict (J ∩ Ioi t), κ t s = 0
  := by
  have hprod : ∀ᵐ p ∂volume.prod volume, p ∈ (J ×ˢ J) \ volterraTriangle J → κ p.1 p.2 = 0 := by
    rw [← Measure.volume_eq_prod]; exact (ae_restrict_iff' ((hJ.prod hJ).diff
      (measurableSet_volterraTriangle hJ))).1 hκ.2
  rw [ae_restrict_iff' hJ]; filter_upwards [Measure.ae_ae_of_ae_prod hprod] with t ht htJ; rw
    [ae_restrict_iff' (hJ.inter measurableSet_Ioi)]; filter_upwards [ht] with s hs hs_mem; exact hs
    ⟨⟨htJ, hs_mem.1⟩, fun h ↦ not_le_of_gt hs_mem.2 h.2.2⟩
/-- Extended `𝒱(L^∞; J)` norm `essSup_{t ∈ J} ∫⁻ s in J, ‖κ t s‖ₑ` of a kernel `κ` on `J`. -/
noncomputable def eVolterraLInftyNorm (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : ℝ≥0∞ := essSup (fun t : ℝ ↦ ∫⁻ s
  in J, ‖κ t s‖ₑ) (volume.restrict J)
/-- Unfolding equation for `eVolterraLInftyNorm`. -/
@[simp, grind =] theorem eVolterraLInftyNorm_apply (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : eVolterraLInftyNorm
  J κ = essSup (fun t : ℝ ↦ ∫⁻ s in J, ‖κ t s‖ₑ) (volume.restrict J) := rfl
/-- Real-valued `𝒱(L^∞; J)` norm `(eVolterraLInftyNorm J κ).toReal` of a kernel `κ` on `J`. -/
noncomputable def volterraLInftyNorm (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : ℝ := (eVolterraLInftyNorm J
  κ).toReal
/-- Unfolding equation for `volterraLInftyNorm`. -/
@[simp, grind =] theorem volterraLInftyNorm_apply (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : volterraLInftyNorm J
  κ = (eVolterraLInftyNorm J κ).toReal := rfl
/-- Volterra kernel of type `L^∞` on `J` (`κ ∈ 𝒱(L^∞; J)`). -/
def IsVolterraKernelLInfty (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : Prop := IsVolterraKernel J κ ∧
  eVolterraLInftyNorm J κ < ⊤
/-- Definitional characterization of `IsVolterraKernelLInfty`. -/
@[simp, grind =] theorem isVolterraKernelLInfty_iff {J : Set ℝ} {κ : ℝ → ℝ → ℝ} :
  IsVolterraKernelLInfty J κ ↔ IsVolterraKernel J κ ∧ eVolterraLInftyNorm J κ < ⊤ := Iff.rfl
/-- Volterra kernel `(t, s) ↦ k(t - s)` for `0 ≤ s < t` and `0` otherwise, induced by `k`. -/
noncomputable def convVolterraKernel (k : ℝ → ℝ) (t s : ℝ) : ℝ := if 0 ≤ s ∧ s < t then k (t - s)
  else 0
/-- Unfolding equation for `convVolterraKernel`. -/
@[simp, grind =] theorem convVolterraKernel_apply (k : ℝ → ℝ) (t s : ℝ) : convVolterraKernel k t s =
  if 0 ≤ s ∧ s < t then k (t - s) else 0 := rfl
/-- For `0 ≤ s`, `convVolterraKernel k t s` equals `if s < t then k (t - s) else 0`. -/
theorem convVolterraKernel_of_nonneg (k : ℝ → ℝ) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) : convVolterraKernel k
  t s = if s < t then k (t - s) else 0 := by simp [convVolterraKernel, hs]
/-- A measurable convolution profile `k : ℝ → ℝ` induces a Volterra kernel on every `J ⊆ ℝ`. -/
theorem isVolterraKernel_convVolterraKernel {k : ℝ → ℝ} (hk : Measurable k) (J : Set ℝ) :
  IsVolterraKernel J (convVolterraKernel k) := by
  refine ⟨?_, ae_restrict_of_ae_restrict_of_subset (t := {p : ℝ × ℝ | p.1 < p.2}) (fun p hp ↦
    lt_of_not_ge fun hle ↦ hp.2 ⟨hp.1.1, hp.1.2, hle⟩) ?_⟩
  · have hset : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < p.1} := (measurableSet_Ici.preimage
      measurable_snd).inter (isOpen_lt continuous_snd continuous_fst).measurableSet
    have heq : Function.uncurry (convVolterraKernel k) = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < p.1}.indicator
      (fun p ↦ k (p.1 - p.2)) := by
      ext ⟨t, s⟩; simp [indicator, convVolterraKernel]
    exact heq ▸ (hk.comp (measurable_fst.sub measurable_snd)).indicator hset
  · filter_upwards [ae_restrict_mem (isOpen_lt continuous_fst continuous_snd).measurableSet] with
      ⟨t, s⟩ (hts : t < s); simp [convVolterraKernel, not_lt_of_gt hts]
/-- Real-valued `L^q(a, b)` slice norm `(eLpNorm f (ENNReal.ofReal q) ...).toReal`. -/
noncomputable def lpSliceNorm (f : ℝ → ℝ) (q a b : ℝ) : ℝ := (eLpNorm f (ENNReal.ofReal q)
  (volume.restrict (Ioo a b))).toReal
/-- Unfolding equation for `lpSliceNorm`. -/
@[simp, grind =] theorem lpSliceNorm_apply (f : ℝ → ℝ) (q a b : ℝ) : lpSliceNorm f q a b = (eLpNorm
  f (ENNReal.ofReal q) (volume.restrict (Ioo a b))).toReal := rfl
/-- Reducible shorthand for `f ∈ L^p(a, b)` with `‖f‖_{L^p(a, b)} ≤ B`. -/
abbrev MemLpSlice (f : ℝ → ℝ) (p : ℝ≥0∞) (a b B : ℝ) : Prop := MemLp f p (volume.restrict (Ioo a b))
  ∧ (eLpNorm f p (volume.restrict (Ioo a b))).toReal ≤ B
/-- Reducible shorthand for paired `(L^1(a, b), L^2(a, b))` slice bounds `≤ B`. -/
abbrev MemLpSlicePair (f₁ f₂ : ℝ → ℝ) (a b B : ℝ) : Prop := MemLpSlice f₁ 1 a b B ∧ MemLpSlice f₂ 2
  a b B
/-- Reducible shorthand for diagonal and increment `L^p` slice bounds of `K` at `x = (t, s)`. -/
abbrev VolterraSliceBounds (p : ℝ≥0∞) (η α : ℝ) (K : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : Prop := MemLpSlice (K
  x.1) p x.2 x.1 (η * (x.1 - x.2) ^ α) ∧ MemLpSlice (fun u ↦ K x.1 u - K x.2 u) p 0 x.2 (η * (x.1 -
  x.2) ^ α)
/-- Reducible shorthand for a `C([0, T]; L^p(0, T))` representative of `t ↦ K t`. -/
abbrev HasContinuousLpRep (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : ℝ → ℝ → ℝ) : Prop := ∃ U : C(Icc 0
  T, Lp ℝ p (volume.restrict (Ioo 0 T))), ∀ t : Icc 0 T, K t.1 =ᵐ[volume.restrict (Ioo 0 T)] U t
/-- Reducible shorthand for a.e. majorization `|K| ≤ KBar` on `△[0, T]`. -/
abbrev MajorizesOnTriangle (T : ℝ) (K KBar : ℝ → ℝ → ℝ) : Prop := ∀ᵐ p ∂volume.restrict
  (volterraTriangle (Icc 0 T)), |K p.1 p.2| ≤ KBar p.1 p.2
/-! ### Deterministic regularity and uniform approximation hypotheses -/
/-- Diagonal Volterra regularity condition on `[0, ∞)` with parameters `(η_T, α_T)`. -/
def HasNonConvKernelDiagBounds (K₁ K₂ : ℝ → ℝ → ℝ) (η α : ℝ → ℝ) : Prop := IsVolterraKernel (Ici 0)
  K₁ ∧ IsVolterraKernel (Ici 0) K₂ ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ T
  → MemLpSlicePair (K₁ t) (K₂ t) s t (η T * (t - s) ^ α T)
/-- Definitional characterization of `HasNonConvKernelDiagBounds`. -/
@[simp, grind =] theorem hasNonConvKernelDiagBounds_iff {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ} :
  HasNonConvKernelDiagBounds K₁ K₂ η α ↔ IsVolterraKernel (Ici 0) K₁ ∧ IsVolterraKernel (Ici 0) K₂ ∧
  ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → MemLpSlicePair (K₁ t) (K₂ t) s t
  (η T * (t - s) ^ α T) := Iff.rfl
/-- Full non-convolution Volterra kernel regularity condition on `[0, ∞)` with `(η_T, α_T)`. -/
def HasNonConvKernelBounds (K₁ K₂ : ℝ → ℝ → ℝ) (η α : ℝ → ℝ) : Prop := HasNonConvKernelDiagBounds K₁
  K₂ η α ∧ ∀ T > 0, ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → MemLpSlicePair (fun u ↦ K₁ t u - K₁ s u) (fun u ↦
  K₂ t u - K₂ s u) 0 s (η T * (t - s) ^ α T)
/-- Definitional characterization of `HasNonConvKernelBounds`. -/
@[simp, grind =] theorem hasNonConvKernelBounds_iff {K₁ K₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ} :
  HasNonConvKernelBounds K₁ K₂ η α ↔ HasNonConvKernelDiagBounds K₁ K₂ η α ∧ ∀ T > 0, ∀ s t, 0 ≤ s →
  s ≤ t → t ≤ T → MemLpSlicePair (fun u ↦ K₁ t u - K₁ s u) (fun u ↦ K₂ t u - K₂ s u) 0 s (η T * (t -
  s) ^ α T) := Iff.rfl
/-- Almost everywhere non-negativity and non-increasing monotonicity of `f` on `S ⊆ ℝ`. -/
def IsAENonnegAntitoneOn (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ A ⊆ S, volume A = 0 ∧ (∀ x ∈ S \ A, 0 ≤
  f x) ∧ AntitoneOn f (S \ A)
/-- Definitional characterization of `IsAENonnegAntitoneOn`. -/
@[simp, grind =] theorem isAENonnegAntitoneOn_iff {f : ℝ → ℝ} {S : Set ℝ} : IsAENonnegAntitoneOn f S
  ↔ ∃ A ⊆ S, volume A = 0 ∧ (∀ x ∈ S \ A, 0 ≤ f x) ∧ AntitoneOn f (S \ A) := Iff.rfl
/-- A pointwise non-negative and antitone function on `S` satisfies `IsAENonnegAntitoneOn`. -/
theorem isAENonnegAntitoneOn_of_antitoneOn {f : ℝ → ℝ} {S : Set ℝ} (hnonneg : ∀ x ∈ S, 0 ≤ f x)
  (hanti : AntitoneOn f S) : IsAENonnegAntitoneOn f S := ⟨∅, empty_subset _, measure_empty, by simpa
  using hnonneg, by simpa using hanti⟩
/-- Restriction of `IsAENonnegAntitoneOn` to a subset `S' ⊆ S`. -/
theorem IsAENonnegAntitoneOn.mono {f : ℝ → ℝ} {S S' : Set ℝ} (hsub : S' ⊆ S) (hf :
  IsAENonnegAntitoneOn f S) : IsAENonnegAntitoneOn f S' := by
  rcases hf with ⟨A, _, hA0, hnn, hanti⟩; have hmem {x : ℝ} (hx : x ∈ S' \ (A ∩ S')) : x ∈ S \ A :=
    ⟨hsub hx.1, fun hA ↦ hx.2 ⟨hA, hx.1⟩⟩; exact ⟨A ∩ S', inter_subset_right, measure_mono_null
    inter_subset_left hA0, fun x hx ↦ hnn x (hmem hx), hanti.mono fun _ hx ↦ hmem hx⟩
/-- Convolution kernel regularity condition on `(0, ∞)` with parameters `(η_T, α_T)`. -/
def HasConvKernelBounds (k₁ k₂ : ℝ → ℝ) (η α : ℝ → ℝ) : Prop := Measurable k₁ ∧ Measurable k₂ ∧
  IsAENonnegAntitoneOn k₁ (Ioi 0) ∧ IsAENonnegAntitoneOn k₂ (Ioi 0) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0
  1 ∧ ∀ t ∈ Icc 0 T, MemLpSlicePair k₁ k₂ 0 t (η T * t ^ α T)
/-- Definitional characterization of `HasConvKernelBounds`. -/
@[simp, grind =] theorem hasConvKernelBounds_iff {k₁ k₂ : ℝ → ℝ} {η α : ℝ → ℝ} : HasConvKernelBounds
  k₁ k₂ η α ↔ Measurable k₁ ∧ Measurable k₂ ∧ IsAENonnegAntitoneOn k₁ (Ioi 0) ∧ IsAENonnegAntitoneOn
  k₂ (Ioi 0) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ ∀ t ∈ Icc 0 T, MemLpSlicePair k₁ k₂ 0 t (η T * t ^
  α T) := Iff.rfl
/-- Explicit-majorant `ξ`-uniform approximation condition for non-convolution Volterra kernels. -/
def HasUnifNonConvKernelApproxWith {Ξ : Type*} (KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ) (KBar₁ KBar₂ : ℝ → ℝ →
  ℝ) (η α : ℝ → ℝ) : Prop := Nonempty Ξ ∧ (∀ ξ, IsVolterraKernel (Ici 0) (KHat₁ ξ) ∧
  IsVolterraKernel (Ici 0) (KHat₂ ξ)) ∧ IsVolterraKernel (Ici 0) KBar₁ ∧ IsVolterraKernel (Ici 0)
  KBar₂ ∧ (∀ t s, 0 ≤ t → 0 ≤ s → 0 ≤ KBar₁ t s ∧ 0 ≤ KBar₂ t s) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1
  ∧ (∀ ξ, MajorizesOnTriangle T (KHat₁ ξ) KBar₁ ∧ MajorizesOnTriangle T (KHat₂ ξ) KBar₂) ∧
  HasContinuousLpRep T 1 KBar₁ ∧ HasContinuousLpRep T 2 KBar₂ ∧ (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
  MemLpSlicePair (KBar₁ t) (KBar₂ t) s t (η T * (t - s) ^ α T)) ∧ ∀ ξ s t, 0 ≤ s → s ≤ t → t ≤ T →
  MemLpSlicePair (fun u ↦ KHat₁ ξ t u - KHat₁ ξ s u) (fun u ↦ KHat₂ ξ t u - KHat₂ ξ s u) 0 s (η T *
  (t - s) ^ α T)
/-- Definitional characterization of `HasUnifNonConvKernelApproxWith`. -/
@[simp, grind =] theorem hasUnifNonConvKernelApproxWith_iff {Ξ : Type*} {KHat₁ KHat₂ : Ξ → ℝ → ℝ →
  ℝ} {KBar₁ KBar₂ : ℝ → ℝ → ℝ} {η α : ℝ → ℝ} : HasUnifNonConvKernelApproxWith KHat₁ KHat₂ KBar₁
  KBar₂ η α ↔ Nonempty Ξ ∧ (∀ ξ, IsVolterraKernel (Ici 0) (KHat₁ ξ) ∧ IsVolterraKernel (Ici 0)
  (KHat₂ ξ)) ∧ IsVolterraKernel (Ici 0) KBar₁ ∧ IsVolterraKernel (Ici 0) KBar₂ ∧ (∀ t s, 0 ≤ t → 0 ≤
  s → 0 ≤ KBar₁ t s ∧ 0 ≤ KBar₂ t s) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ (∀ ξ, MajorizesOnTriangle
  T (KHat₁ ξ) KBar₁ ∧ MajorizesOnTriangle T (KHat₂ ξ) KBar₂) ∧ HasContinuousLpRep T 1 KBar₁ ∧
  HasContinuousLpRep T 2 KBar₂ ∧ (∀ s t, 0 ≤ s → s ≤ t → t ≤ T → MemLpSlicePair (KBar₁ t) (KBar₂ t)
  s t (η T * (t - s) ^ α T)) ∧ ∀ ξ s t, 0 ≤ s → s ≤ t → t ≤ T → MemLpSlicePair (fun u ↦ KHat₁ ξ t u
  - KHat₁ ξ s u) (fun u ↦ KHat₂ ξ t u - KHat₂ ξ s u) 0 s (η T * (t - s) ^ α T) := Iff.rfl
/-- `ξ`-uniform approximation condition for non-convolution Volterra kernels on `[0, ∞)`. -/
def HasUnifNonConvKernelApprox {Ξ : Type*} (KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ) (η α : ℝ → ℝ) : Prop := ∃
  KBar₁ KBar₂ : ℝ → ℝ → ℝ, HasUnifNonConvKernelApproxWith KHat₁ KHat₂ KBar₁ KBar₂ η α
/-- Definitional characterization of `HasUnifNonConvKernelApprox`. -/
@[simp, grind =] theorem hasUnifNonConvKernelApprox_iff {Ξ : Type*} {KHat₁ KHat₂ : Ξ → ℝ → ℝ → ℝ} {η
  α : ℝ → ℝ} : HasUnifNonConvKernelApprox KHat₁ KHat₂ η α ↔ ∃ KBar₁ KBar₂ : ℝ → ℝ → ℝ,
  HasUnifNonConvKernelApproxWith KHat₁ KHat₂ KBar₁ KBar₂ η α := Iff.rfl
/-- Explicit-majorant `ξ`-uniform approximation condition for convolution kernels on `(0, ∞)`. -/
def HasUnifConvKernelApproxWith {Ξ : Type*} (kHat₁ kHat₂ : Ξ → ℝ → ℝ) (kBar₁ kBar₂ : ℝ → ℝ) (η α : ℝ
  → ℝ) : Prop := Nonempty Ξ ∧ (∀ ξ, Measurable (kHat₁ ξ) ∧ Measurable (kHat₂ ξ) ∧
  IsAENonnegAntitoneOn (kHat₁ ξ) (Ioi 0) ∧ IsAENonnegAntitoneOn (kHat₂ ξ) (Ioi 0)) ∧ Measurable
  kBar₁ ∧ Measurable kBar₂ ∧ (∀ x ∈ Ioi 0, 0 ≤ kBar₁ x ∧ 0 ≤ kBar₂ x) ∧ AntitoneOn kBar₁ (Ioi 0) ∧
  AntitoneOn kBar₂ (Ioi 0) ∧ (∀ ξ, (∀ᵐ x ∂volume.restrict (Ioi 0), kHat₁ ξ x ≤ kBar₁ x) ∧ ∀ᵐ x
  ∂volume.restrict (Ioi 0), kHat₂ ξ x ≤ kBar₂ x) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ ∀ t ∈ Icc 0 T,
  MemLpSlicePair kBar₁ kBar₂ 0 t (η T * t ^ α T)
/-- Definitional characterization of `HasUnifConvKernelApproxWith`. -/
@[simp, grind =] theorem hasUnifConvKernelApproxWith_iff {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ}
  {kBar₁ kBar₂ : ℝ → ℝ} {η α : ℝ → ℝ} : HasUnifConvKernelApproxWith kHat₁ kHat₂ kBar₁ kBar₂ η α ↔
  Nonempty Ξ ∧ (∀ ξ, Measurable (kHat₁ ξ) ∧ Measurable (kHat₂ ξ) ∧ IsAENonnegAntitoneOn (kHat₁ ξ)
  (Ioi 0) ∧ IsAENonnegAntitoneOn (kHat₂ ξ) (Ioi 0)) ∧ Measurable kBar₁ ∧ Measurable kBar₂ ∧ (∀ x ∈
  Ioi 0, 0 ≤ kBar₁ x ∧ 0 ≤ kBar₂ x) ∧ AntitoneOn kBar₁ (Ioi 0) ∧ AntitoneOn kBar₂ (Ioi 0) ∧ (∀ ξ,
  (∀ᵐ x ∂volume.restrict (Ioi 0), kHat₁ ξ x ≤ kBar₁ x) ∧ ∀ᵐ x ∂volume.restrict (Ioi 0), kHat₂ ξ x ≤
  kBar₂ x) ∧ ∀ T > 0, 0 < η T ∧ α T ∈ Ioc 0 1 ∧ ∀ t ∈ Icc 0 T, MemLpSlicePair kBar₁ kBar₂ 0 t (η T *
  t ^ α T) := Iff.rfl
/-- `ξ`-uniform approximation condition for convolution kernels `(kHat₁, kHat₂)` on `(0, ∞)`. -/
def HasUnifConvKernelApprox {Ξ : Type*} (kHat₁ kHat₂ : Ξ → ℝ → ℝ) (η α : ℝ → ℝ) : Prop := ∃ kBar₁
  kBar₂ : ℝ → ℝ, HasUnifConvKernelApproxWith kHat₁ kHat₂ kBar₁ kBar₂ η α
/-- Definitional characterization of `HasUnifConvKernelApprox`. -/
@[simp, grind =] theorem hasUnifConvKernelApprox_iff {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ} {η α : ℝ
  → ℝ} : HasUnifConvKernelApprox kHat₁ kHat₂ η α ↔ ∃ kBar₁ kBar₂ : ℝ → ℝ,
  HasUnifConvKernelApproxWith kHat₁ kHat₂ kBar₁ kBar₂ η α := Iff.rfl
/-! ### `L^q` increment bound for almost everywhere non-increasing convolution profiles -/
private noncomputable abbrev rIoo (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)
private lemma rpow_add_rpow_le_add_rpow {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 1 ≤ q) : x ^ q +
  y ^ q ≤ (x + y) ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; rcases (add_nonneg hx hy).eq_or_lt with h0 | hpos
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hq0.ne']
  · have hpart (z : ℝ) (hz : 0 ≤ z) (hzle : z ≤ x + y) : (z / (x + y)) ^ q ≤ z / (x + y) := by
      rcases hz.eq_or_lt with rfl | hzpos; · simp [Real.zero_rpow hq0.ne']
      simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hzpos hpos) ((div_le_one hpos).2 hzle)
        hq
    have hsum := (add_le_add (hpart x hx (le_add_of_nonneg_right hy)) (hpart y hy
      (le_add_of_nonneg_left hx))).trans_eq (by rw [← add_div, div_self hpos.ne']); have hmul :=
      mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le q); rwa [one_mul, add_mul,
      Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos
      hpos q).ne', div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne'] at hmul
private lemma lintegral_sub_left_Ioo {g : ℝ → ℝ≥0∞} (r a b : ℝ) : ∫⁻ u in Ioo a b, g (r - u) = ∫⁻ v
  in Ioo (r - b) (r - a), g v := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  conv_rhs => rw [← lintegral_sub_left_eq_self _ r]
  refine lintegral_congr fun u ↦ ?_; by_cases hu : u ∈ Ioo a b
  · have hu' := mem_Ioo.1 hu; rw [indicator_of_mem hu, indicator_of_mem (mem_Ioo.2 ⟨by linarith, by
      linarith⟩)]
  · rw [indicator_of_notMem hu, indicator_of_notMem (s := Ioo (r - b) (r - a)) fun h ↦ hu (mem_Ioo.2
      ⟨by linarith [(mem_Ioo.1 h).2], by linarith [(mem_Ioo.1 h).1]⟩)]
private lemma lintegral_split_Ioo {g : ℝ → ℝ≥0∞} {a b c : ℝ} (_hab : a ≤ b) (_hbc : b ≤ c) : (∫⁻ v
  in Ioo a b, g v) + (∫⁻ v in Ioo b c, g v) = ∫⁻ v in Ioo a c, g v := by
  rw [← lintegral_union measurableSet_Ioo (Set.disjoint_iff.2 fun x hx ↦ lt_irrefl x ((mem_Ioo.1
    hx.1).2.trans (mem_Ioo.1 hx.2).1)), ← lintegral_indicator (measurableSet_Ioo.union
    measurableSet_Ioo), ← lintegral_indicator measurableSet_Ioo]
  have hne_b : ∀ᵐ x ∂volume, x ≠ b := ae_iff.2 (by simp)
  refine lintegral_congr_ae (hne_b.mono fun x hxb ↦ ?_)
  have hmem : x ∈ Ioo a b ∪ Ioo b c ↔ x ∈ Ioo a c := by
    refine ⟨?_, fun hx ↦ hxb.lt_or_gt.imp (fun h ↦ ⟨(mem_Ioo.1 hx).1, h⟩)
      fun h ↦ ⟨h, (mem_Ioo.1 hx).2⟩⟩
    rintro (h | h) <;> { rw [mem_Ioo] at h; exact mem_Ioo.2 ⟨by linarith, by linarith⟩ }
  simp [indicator, hmem]
/-- `L^q(0, s)` shift-increment bound `≤ ‖f‖_{L^q(0, t - s)}` for a.e. antitone `f ≥ 0`. -/
theorem memLp_and_eLpNorm_conv_increment_le {T q : ℝ} {f : ℝ → ℝ} (hq : 1 ≤ q) (hf : MemLp f
  (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))) (hmono : IsAENonnegAntitoneOn f (Ioo 0 T)) {s t :
  ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) : MemLpSlice (fun u ↦ f (t - u) - f (s - u))
  (ENNReal.ofReal q) 0 s (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Ioo 0 (t - s)))).toReal
  := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq; have hp0 : ENNReal.ofReal q ≠ 0 :=
    (ENNReal.ofReal_pos.2 hq0).ne'; have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases hs.eq_or_lt with rfl | hs_pos; · exact ⟨by simp, by simp⟩
  rcases hst.eq_or_lt with rfl | hst_lt; · exact ⟨by simp, by simp⟩
  let fm : ℝ → ℝ := hf.aestronglyMeasurable.mk f; have hfm_meas : Measurable fm :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable; have hfm_ae : f =ᵐ[rIoo 0 T] fm :=
    hf.aestronglyMeasurable.ae_eq_mk; have hsub_ae (r : ℝ) {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ u ∂volume, P (r - u) := (Measure.measurePreserving_sub_left volume
    r).quasiMeasurePreserving.ae h
  have hshift_ae (r : ℝ) (hsr : s ≤ r) (hrT : r ≤ T) : (fun u ↦ f (r - u)) =ᵐ[rIoo 0 s] fun u ↦ fm
    (r - u) := by
    filter_upwards [ae_restrict_of_ae (hsub_ae r ((ae_restrict_iff' measurableSet_Ioo).1 hfm_ae)),
      ae_restrict_mem measurableSet_Ioo] with u hu hu_mem; rw [mem_Ioo] at hu_mem; exact hu
      (mem_Ioo.2 ⟨by linarith, by linarith⟩)
  have hdiff_ae : (fun u ↦ f (t - u) - f (s - u)) =ᵐ[rIoo 0 s] fun u ↦ fm (t - u) - fm (s - u) :=
    (hshift_ae t hst_lt.le htT).sub (hshift_ae s le_rfl (hst_lt.le.trans htT)); have hdm_meas :
    Measurable (fun u ↦ fm (t - u) - fm (s - u)) := (hfm_meas.comp (measurable_const.sub
    measurable_id)).sub (hfm_meas.comp (measurable_const.sub measurable_id)); rcases hmono with ⟨A,
    _, hA0, hnn, hanti⟩; have hnotA : ∀ᵐ x ∂volume, x ∉ A := compl_mem_ae_iff.2 hA0
  have hpt_ae : ∀ᵐ u ∂rIoo 0 s, ‖fm (t - u) - fm (s - u)‖ₑ ^ q + ‖fm (t - u)‖ₑ ^ q ≤ ‖fm (s - u)‖ₑ ^
    q := by
    filter_upwards [hshift_ae t hst_lt.le htT, hshift_ae s le_rfl (hst_lt.le.trans htT),
      ae_restrict_of_ae (hsub_ae t hnotA), ae_restrict_of_ae (hsub_ae s hnotA), ae_restrict_mem
      measurableSet_Ioo] with u hft hfs htuA hsuA hu; rw [← hft, ← hfs]; rw [mem_Ioo] at hu; have
      htu_m : t - u ∈ Ioo 0 T \ A := ⟨mem_Ioo.2 ⟨by linarith, by linarith⟩, htuA⟩; have hsu_m : s -
      u ∈ Ioo 0 T \ A := ⟨mem_Ioo.2 ⟨by linarith, by linarith⟩, hsuA⟩; have ha0 := hnn (t - u)
      htu_m; have hab := hanti hsu_m htu_m (by linarith)
    have hreal : |f (t - u) - f (s - u)| ^ q + |f (t - u)| ^ q ≤ |f (s - u)| ^ q := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg ha0, abs_of_nonneg
        (ha0.trans hab)]
      simpa [sub_add_cancel] using rpow_add_rpow_le_add_rpow (sub_nonneg.2 hab) ha0 hq
    simpa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
      ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)]
      using ENNReal.ofReal_le_ofReal hreal
  have hfin_T : ∫⁻ v in Ioo 0 T, ‖fm v‖ₑ ^ q < ⊤ := by
    have hlt := (hf.ae_eq hfm_ae).eLpNorm_lt_top; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0
      hptop hfm_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hlt; exact
      (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 hq0)).1 hlt
  have hcov_t : ∫⁻ v in Ioo (t - s) t, ‖fm v‖ₑ ^ q = ∫⁻ u in Ioo 0 s, ‖fm (t - u)‖ₑ ^ q := by
    simpa [sub_zero] using (lintegral_sub_left_Ioo (g := fun v ↦ ‖fm v‖ₑ ^ q) t 0 s).symm
  have hcov_s : ∫⁻ u in Ioo 0 s, ‖fm (s - u)‖ₑ ^ q = ∫⁻ v in Ioo 0 s, ‖fm v‖ₑ ^ q := by
    simpa [sub_self, sub_zero] using lintegral_sub_left_Ioo (g := fun v ↦ ‖fm v‖ₑ ^ q) s 0 s
  have hint_le : (∫⁻ u in Ioo 0 s, ‖fm (t - u) - fm (s - u)‖ₑ ^ q) + (∫⁻ v in Ioo (t - s) t, ‖fm v‖ₑ
    ^ q) ≤ (∫⁻ v in Ioo 0 (t - s), ‖fm v‖ₑ ^ q) + (∫⁻ v in Ioo (t - s) t, ‖fm v‖ₑ ^ q) := by
    conv_lhs => rw [hcov_t, ← lintegral_add_left (hdm_meas.eNorm.pow_const q)]
    refine (lintegral_mono_ae hpt_ae).trans (hcov_s.le.trans ?_)
    rw [lintegral_split_Ioo (a := 0) (b := t - s) (c := t) (sub_nonneg.2 hst_lt.le) (by linarith), ←
      lintegral_split_Ioo (a := 0) (b := s) (c := t) hs_pos.le hst_lt.le]; exact le_self_add
  have hmid_ne : (∫⁻ v in Ioo (t - s) t, ‖fm v‖ₑ ^ q) ≠ ⊤ := ((lintegral_mono_set (Ioo_subset_Ioo
    (by linarith) htT)).trans_lt hfin_T).ne; have hsub_ts : Ioo 0 (t - s) ⊆ Ioo 0 T :=
    Ioo_subset_Ioo_right (by linarith)
  have heLp_le : eLpNorm (fun u ↦ f (t - u) - f (s - u)) (ENNReal.ofReal q) (rIoo 0 s) ≤ eLpNorm f
    (ENNReal.ofReal q) (rIoo 0 (t - s)) := by
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_ts
      hfm_ae), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hdm_meas.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hfm_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]; exact ENNReal.rpow_le_rpow ((ENNReal.add_le_add_iff_right
      hmid_ne).1 hint_le) (by positivity)
  have hf_ts := hf.mono_measure (Measure.restrict_mono_set volume hsub_ts); exact ⟨memLp_iff.2
    (heLp_le.trans_lt hf_ts.eLpNorm_lt_top), ENNReal.toReal_mono hf_ts.eLpNorm_ne_top heLp_le⟩
/-! ### Continuity on `△[0, T]` of slice norms of `C^0([0, T]; L^p(0, T))` maps -/
private lemma toReal_eLpNorm_sub_le_norm {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (v w : Lp ℝ p (rIoo 0 T))
  {S : Set ℝ} (hS : S ⊆ Ioo 0 T) : (eLpNorm v p (volume.restrict S)).toReal - (eLpNorm w p
  (volume.restrict S)).toReal ≤ ‖v - w‖ := by
  have hsub_m := Measure.restrict_mono_set volume hS; have hwS := (Lp.memLp w).mono_measure hsub_m;
    have hvw_add : (⇑v : ℝ → ℝ) = (⇑v - ⇑w) + ⇑w := funext fun _ ↦ (sub_add_cancel _ _).symm
  have htri : eLpNorm v p (volume.restrict S) ≤ eLpNorm (v - w) p (rIoo 0 T) + eLpNorm w p
    (volume.restrict S) := by
    rw [hvw_add]; exact (eLpNorm_add_le Fact.out).trans (by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hS (Lp.coeFn_sub v w).symm)]
      gcongr)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨(Lp.memLp (v - w)).eLpNorm_ne_top,
    hwS.eLpNorm_ne_top⟩) htri; rw [ENNReal.toReal_add (Lp.memLp (v - w)).eLpNorm_ne_top
    hwS.eLpNorm_ne_top, ← Lp.norm_def] at hreal; linarith
private lemma continuousOn_slice_of_continuousOn_lp {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT : 0 < T)
  (hp : p ≠ ⊤) {V : ℝ × ℝ → Lp ℝ p (rIoo 0 T)} (hV : ContinuousOn V (volterraTriangle (Icc 0 T))) {φ
  ψ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (volterraTriangle (Icc 0 T))) (hψ : ContinuousOn ψ
  (volterraTriangle (Icc 0 T))) (hord : ∀ x ∈ volterraTriangle (Icc 0 T), 0 ≤ φ x ∧ φ x ≤ ψ x ∧ ψ x
  ≤ T) : ContinuousOn (fun x : ℝ × ℝ ↦ (eLpNorm (V x) p (rIoo (φ x) (ψ x))).toReal)
  (volterraTriangle (Icc 0 T)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'; have hq0 : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 hp; intro p₀ hp₀
  have hfixed : ContinuousWithinAt (fun x : ℝ × ℝ ↦ (eLpNorm (V p₀) p (rIoo (φ x) (ψ x))).toReal)
    (volterraTriangle (Icc 0 T)) p₀ := by
    let f₀ (u : ℝ) : ℝ := ‖(V p₀) u‖ ^ p.toReal; have hf₀_nn (u : ℝ) : 0 ≤ f₀ u := Real.rpow_nonneg
      (norm_nonneg _) _; have hint : IntegrableOn f₀ (Ioo 0 T) volume := (Lp.memLp (V
      p₀)).integrable_norm_rpow hp0 hp
    have hint_Icc : IntegrableOn f₀ (Icc 0 T) volume := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioo]
    have hprim := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      ⟨le_rfl, hT.le⟩; have hψ_mem (x : ℝ × ℝ) (hx : x ∈ volterraTriangle (Icc 0 T)) : φ x ∈ Icc 0 T
      ∧ ψ x ∈ Icc 0 T := ⟨⟨(hord x hx).1, (hord x hx).2.1.trans (hord x hx).2.2⟩, ⟨(hord x
      hx).1.trans (hord x hx).2.1, (hord x hx).2.2⟩⟩; have hcont := ((hprim.comp hψ fun x hx ↦
      (hψ_mem x hx).2).sub (hprim.comp hφ fun x hx ↦ (hψ_mem x hx).1)).rpow_const (p := 1 /
      p.toReal) fun _ _ ↦ Or.inr (by positivity); have hint_iv {a b : ℝ} (ha : a ∈ Icc 0 T) (hb : b
      ∈ Icc 0 T) : IntervalIntegrable f₀ volume a b := intervalIntegrable_iff.2 (hint_Icc.mono_set
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)))
    have heq_on (x : ℝ × ℝ) (hx : x ∈ volterraTriangle (Icc 0 T)) : (eLpNorm (V p₀) p (rIoo (φ x) (ψ
      x))).toReal = ((∫ u in (0 : ℝ)..(ψ x), f₀ u) - (∫ u in (0 : ℝ)..(φ x), f₀ u)) ^ (1 / p.toReal)
      := by
      rcases hord x hx with ⟨h0φ, hφψ, hψT⟩; have hsub := Ioo_subset_Ioo h0φ hψT
      have hsplit : (∫ u in (0 : ℝ)..(ψ x), f₀ u) - (∫ u in (0 : ℝ)..(φ x), f₀ u) = ∫ u in Ioo (φ x)
        (ψ x), f₀ u := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_iv ⟨le_rfl, hT.le⟩ (hψ_mem x
          hx).1) (hint_iv (hψ_mem x hx).1 (hψ_mem x hx).2), add_sub_cancel_left,
          intervalIntegral.integral_of_le hφψ, integral_Ioc_eq_integral_Ioo]
      have hmem_s := (Lp.memLp (V p₀)).mono_measure (Measure.restrict_mono_set volume hsub); rw
        [hsplit, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmem_s.aestronglyMeasurable, ←
        ENNReal.toReal_rpow]; congr 1
      have hcongr : ∫⁻ u in Ioo (φ x) (ψ x), ‖(V p₀) u‖ₑ ^ p.toReal = ∫⁻ u in Ioo (φ x) (ψ x),
        ENNReal.ofReal (f₀ u) := lintegral_congr fun _ ↦ by
          dsimp only [f₀]; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub) (Eventually.of_forall
        hf₀_nn), ENNReal.toReal_ofReal (integral_nonneg hf₀_nn)]
    exact (hcont p₀ hp₀).congr (fun x hx ↦ heq_on x hx) (heq_on p₀ hp₀)
  rw [Metric.continuousWithinAt_iff]; intro ε hε; obtain ⟨δ₁, hδ₁, h₁⟩ :=
    Metric.continuousWithinAt_iff.1 (hV p₀ hp₀) (ε / 2) (half_pos hε); obtain ⟨δ₂, hδ₂, h₂⟩ :=
    Metric.continuousWithinAt_iff.1 hfixed (ε / 2) (half_pos hε); refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun x hx hdist ↦ ?_⟩
  have hd₁ : ‖V x - V p₀‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact h₁ hx (hdist.trans_le (min_le_left _ _))
  have hd₂ := h₂ hx (hdist.trans_le (min_le_right _ _)); rw [Real.dist_eq] at hd₂ ⊢; have hsub :=
    Ioo_subset_Ioo (hord x hx).1 (hord x hx).2.2; have htri := abs_sub_le_iff.2
    ⟨toReal_eLpNorm_sub_le_norm (V x) (V p₀) hsub, (toReal_eLpNorm_sub_le_norm (V p₀) (V x)
    hsub).trans_eq (norm_sub_rev (V p₀) (V x))⟩; linarith [abs_sub_le ((eLpNorm (V x) p (rIoo (φ x)
    (ψ x))).toReal) ((eLpNorm (V p₀) p (rIoo (φ x) (ψ x))).toReal) ((eLpNorm (V p₀) p (rIoo (φ p₀)
    (ψ p₀))).toReal)]
/-- Continuity on `△[0, T]` of `(t, s) ↦ ‖U(t)‖_{L^p(s, t)}` for continuous `U : [0, T] → L^p`. -/
theorem continuousOn_eLpNorm_diag_volterraTriangle {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT : 0 < T)
  (hp : p ≠ ⊤) {U : ℝ → Lp ℝ p (volume.restrict (Ioo 0 T))} (hU : ContinuousOn U (Icc 0 T)) :
  ContinuousOn (fun x : ℝ × ℝ ↦ (eLpNorm (U x.1) p (volume.restrict (Ioo x.2 x.1))).toReal)
  (volterraTriangle (Icc 0 T)) := continuousOn_slice_of_continuousOn_lp hT hp (hU.comp
  continuous_fst.continuousOn fun _ hx ↦ (mem_volterraTriangle_iff.1 hx).1)
  continuous_snd.continuousOn continuous_fst.continuousOn fun _ (hx : _ ∈ volterraTriangle (Icc 0
  T)) ↦ ⟨hx.2.1.1, hx.2.2, hx.1.2⟩
/-- Continuity on `△[0, T]` of `(t, s) ↦ ‖U(t) - U(s)‖_{L^p(0, s)}` for continuous `U`. -/
theorem continuousOn_eLpNorm_sub_volterraTriangle {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT : 0 < T) (hp
  : p ≠ ⊤) {U : ℝ → Lp ℝ p (volume.restrict (Ioo 0 T))} (hU : ContinuousOn U (Icc 0 T)) :
  ContinuousOn (fun x : ℝ × ℝ ↦ (eLpNorm (U x.1 - U x.2) p (volume.restrict (Ioo 0 x.2))).toReal)
  (volterraTriangle (Icc 0 T)) := continuousOn_slice_of_continuousOn_lp hT hp ((hU.comp
  continuous_fst.continuousOn fun _ hx ↦ (mem_volterraTriangle_iff.1 hx).1).sub (hU.comp
  continuous_snd.continuousOn fun _ hx ↦ (mem_volterraTriangle_iff.1 hx).2.1)) continuousOn_const
  continuous_snd.continuousOn fun _ (hx : _ ∈ volterraTriangle (Icc 0 T)) ↦ ⟨le_rfl, hx.2.1.1,
  hx.2.1.2⟩
/-- Bundled `C(Icc 0 T, Lp ℝ p (volume.restrict (Ioo 0 T)))` slice-norm continuity on `△[0, T]`. -/
theorem continuousOn_eLpNorm_continuousMap_volterraTriangle {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hT :
  0 < T) (hp : p ≠ ⊤) (U : C(Icc 0 T, Lp ℝ p (volume.restrict (Ioo 0 T)))) : ContinuousOn (fun x : ℝ
  × ℝ ↦ (eLpNorm (U (projIcc 0 T hT.le x.1)) p (volume.restrict (Ioo x.2 x.1))).toReal)
  (volterraTriangle (Icc 0 T)) ∧ ContinuousOn (fun x : ℝ × ℝ ↦ (eLpNorm (U (projIcc 0 T hT.le x.1) -
  U (projIcc 0 T hT.le x.2)) p (volume.restrict (Ioo 0 x.2))).toReal) (volterraTriangle (Icc 0 T))
  := by
  obtain ⟨f, hf_eq, hcont⟩ : ∃ f : ℝ → Lp ℝ p (rIoo 0 T), (∀ t, f t = U (projIcc 0 T hT.le t)) ∧
    ContinuousOn f (Icc 0 T) := ⟨_, fun _ ↦ rfl, (U.continuous.comp
    continuous_projIcc).continuousOn⟩; exact ⟨(continuousOn_eLpNorm_diag_volterraTriangle hT hp
    hcont).congr (fun x _ ↦ by simp only [hf_eq]), (continuousOn_eLpNorm_sub_volterraTriangle hT hp
    hcont).congr (fun x _ ↦ by simp only [hf_eq])⟩
/-! ### Unique `C^α([0, T]; L^p(0, T))` representative of a Volterra kernel -/
private lemma dense_subtype_of_null_diff_Icc {T : ℝ} (hT : 0 < T) {D : Set ℝ} (hsub : D ⊆ Icc 0 T)
  (hnull : volume (Icc 0 T \ D) = 0) : Dense {x : Icc 0 T | x.1 ∈ D} := by
  rw [Metric.dense_iff]; rintro ⟨x, hx⟩ r hr
  have hab : max 0 (x - r / 2) < min T (x + r / 2) := lt_min (max_lt hT (by linarith [hx.2]))
    (max_lt (by linarith [hx.1]) (by linarith))
  have hpos : 0 < volume (Ioo (max 0 (x - r / 2)) (min T (x + r / 2))) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have hne : (Ioo (max 0 (x - r / 2)) (min T (x + r / 2)) ∩ D).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; exact hpos.ne' (measure_mono_null (t
      := Icc 0 T \ D) (fun y hy ↦ ⟨⟨(le_max_left _ _).trans hy.1.le, hy.2.le.trans (min_le_left _
      _)⟩, fun hyD ↦ Set.notMem_empty y (hemp ▸ mem_inter hy hyD)⟩) hnull)
  rcases hne with ⟨y, hyIoo, hyD⟩; refine ⟨⟨y, hsub hyD⟩, ?_, hyD⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right 0 (x
    - r / 2), hyIoo.1], by linarith [min_le_right T (x + r / 2), hyIoo.2]⟩
private lemma exists_good_point_in_Ioo {a b : ℝ} (hab : a < b) {N : Set ℝ} (hN : volume N = 0) : ∃ u
  ∈ Ioo a b, u ∉ N := by
  have hpos : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  by_contra h; push Not at h; exact hpos.ne' (measure_mono_null h hN)
private lemma eLpNorm_diff_split_volterra {T : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f g : ℝ → ℝ} {u t : ℝ}
  (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) (hft : f =ᵐ[rIoo t T] 0) (hgu : g =ᵐ[rIoo u T] 0) :
  eLpNorm (fun v ↦ f v - g v) p (rIoo 0 T) ≤ eLpNorm (fun v ↦ f v - g v) p (rIoo 0 u) + eLpNorm f p
  (rIoo u t) := by
  have hae : (fun v ↦ f v - g v) =ᵐ[rIoo 0 T] (Ioo 0 u).indicator (fun v ↦ f v - g v) + (Ioo u
    t).indicator f := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hft),
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 hgu), ae_restrict_of_ae
      (compl_mem_ae_iff.2 (measure_singleton u)), ae_restrict_of_ae (compl_mem_ae_iff.2
      (measure_singleton t)), ae_restrict_mem measurableSet_Ioo] with v hfv hgv hvu hvt hv; rw
      [mem_Ioo] at hv; simp only [Pi.add_apply]; rcases lt_trichotomy v u with hlt_u | rfl | hgt_u
    · rw [indicator_of_mem (s := Ioo 0 u) ⟨hv.1, hlt_u⟩, indicator_of_notMem (s := Ioo u t) (fun h ↦
        lt_irrefl v (hlt_u.trans h.1)), add_zero]
    · exact (hvu rfl).elim
    · rcases lt_trichotomy v t with hlt_t | rfl | hgt_t
      · rw [indicator_of_notMem (s := Ioo 0 u) (fun h ↦ lt_irrefl u (hgt_u.trans h.2)),
          indicator_of_mem (s := Ioo u t) ⟨hgt_u, hlt_t⟩, hgv ⟨hgt_u, hv.2⟩, Pi.zero_apply,
          sub_zero, zero_add]
      · exact (hvt rfl).elim
      · rw [indicator_of_notMem (s := Ioo 0 u) (fun h ↦ not_le_of_gt (hut.trans_lt hgt_t) h.2.le),
          indicator_of_notMem (s := Ioo u t) (fun h ↦ lt_irrefl t (hgt_t.trans h.2)), hfv ⟨hgt_t,
          hv.2⟩, hgv ⟨hut.trans_lt hgt_t, hv.2⟩, Pi.zero_apply, sub_zero, add_zero]
  rw [eLpNorm_congr_ae hae]; refine (eLpNorm_add_le hp1).trans_eq ?_
  simp only [rIoo, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioo, Ioo_inter_Ioo, max_eq_right le_rfl, min_eq_left
    (hut.trans htT), max_eq_left hu, min_eq_left htT]
private lemma norm_toLp_sub_le_of_slices {T B₁ B₂ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ℝ → ℝ} {u t
  : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htT : t ≤ T) (hft : f =ᵐ[rIoo t T] 0) (hgu : g =ᵐ[rIoo u T] 0)
  (hmf : MemLp f p (rIoo 0 T)) (hmg : MemLp g p (rIoo 0 T)) (hinc : MemLpSlice (fun v ↦ f v - g v) p
  0 u B₁) (hdiag : MemLpSlice f p u t B₂) : ‖hmf.toLp f - hmg.toLp g‖ ≤ B₁ + B₂ := by
  have hsub_ae : ⇑(hmf.toLp f - hmg.toLp g) =ᵐ[rIoo 0 T] fun v ↦ f v - g v := by
    filter_upwards [Lp.coeFn_sub (hmf.toLp f) (hmg.toLp g), hmf.coeFn_toLp, hmg.coeFn_toLp] with v
      h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
  have heLp := (eLpNorm_congr_ae hsub_ae).trans_le (eLpNorm_diff_split_volterra (p := p) Fact.out hu
    hut htT hft hgu); have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨hinc.1.eLpNorm_ne_top, hdiag.1.eLpNorm_ne_top⟩) heLp; rw [ENNReal.toReal_add
    hinc.1.eLpNorm_ne_top hdiag.1.eLpNorm_ne_top, ← Lp.norm_def] at hreal; linarith [hinc.2,
    hdiag.2]
private lemma holderWith_of_dist_le {X Y : Type*} [MetricSpace X] [MetricSpace Y] {C α : ℝ} (hC : 0
  ≤ C) (hα : 0 ≤ α) {f : X → Y} (h : ∀ x y : X, dist (f x) (f y) ≤ C * dist x y ^ α) : HolderWith
  (⟨C, hC⟩ : ℝ≥0) (⟨α, hα⟩ : ℝ≥0) f := by
  set C' : ℝ≥0 := ⟨C, hC⟩; set α' : ℝ≥0 := ⟨α, hα⟩; intro x y; rw [edist_dist, edist_dist]; refine
    (ENNReal.ofReal_le_ofReal (h x y)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα,
    ENNReal.ofReal_eq_coe_nnreal hC]; rfl
private lemma exists_holderSpace_extend {X Y : Type*} [MetricSpace X] [CompactSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {S : Set X} (hS : Dense S) {C α : ℝ}
  (hC : 0 ≤ C) (hα : 0 < α) (g : S → Y) (hg : ∀ x y : S, dist (g x) (g y) ≤ C * dist x y ^ α) : ∃ U
  : TauCeti.HolderSpace ⟨α, hα.le⟩ X Y, ∀ x : S, U.toBoundedContinuousFunction x.1 = g x := by
  have hg_uc : UniformContinuous g := (holderWith_of_dist_le hC hα.le hg).uniformContinuous hα;
    obtain ⟨Ufun, hU_cont, hU_eq⟩ : ∃ Ufun : X → Y, Continuous Ufun ∧ ∀ x : S, Ufun x.1 = g x :=
    ⟨hS.extend g, (hS.uniformContinuous_extend hg_uc).continuous, hS.extend_of_ind hg_uc⟩
  have hU_dist (x y : X) : dist (Ufun x) (Ufun y) ≤ C * dist x y ^ α := by
    have hcl : IsClosed {z : X × X | dist (Ufun z.1) (Ufun z.2) ≤ C * dist z.1 z.2 ^ α} :=
      isClosed_le ((hU_cont.comp continuous_fst).dist (hU_cont.comp continuous_snd))
      (continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr hα.le))
    have hsub : S ×ˢ S ⊆ {z : X × X | dist (Ufun z.1) (Ufun z.2) ≤ C * dist z.1 z.2 ^ α} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; change dist (Ufun a) (Ufun b) ≤ C * dist a b ^ α
      rw [hU_eq ⟨a, ha⟩, hU_eq ⟨b, hb⟩]; exact hg ⟨a, ha⟩ ⟨b, hb⟩
    have hmem : (x, y) ∈ closure (S ×ˢ S) := by rw [(hS.prod hS).closure_eq]; trivial
    exact hcl.closure_subset_iff.2 hsub hmem
  exact ⟨TauCeti.HolderSpace.ofBoundedContinuousFunction (BoundedContinuousFunction.mkOfCompact
    ⟨Ufun, hU_cont⟩) ⟨⟨C, hC⟩, holderWith_of_dist_le hC hα.le hU_dist⟩, fun x ↦
      ((congr_arg (fun f : X →ᵇ Y ↦ f x.1)
        (TauCeti.HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _)).trans
        (BoundedContinuousFunction.mkOfCompact_apply _ _)).trans (hU_eq x)⟩
private lemma null_diff_of_ae_restrict_Icc {T : ℝ} {D : Set ℝ} (h : ∀ᵐ t ∂volume.restrict (Icc 0 T),
  t ∈ D) : volume (Icc 0 T \ D) = 0 := by
  rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at h; exact measure_mono_null (s := Icc 0 T
    \ D) (t := Dᶜ ∩ Icc 0 T) (fun x hx ↦ ⟨hx.2, hx.1⟩) h
/-- Unique `C^α([0, T]; L^p(0, T))` representative of a Volterra kernel satisfying a.e. bounds. -/
theorem existsUnique_holder_rep_of_ae_volterra_bounds {T η α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ →
  ℝ → ℝ} (hT : 0 < T) (hp : p ≠ ⊤) (hη : 0 < η) (hα : α ∈ Ioc 0 1) (hK : IsVolterraKernel (Icc 0 T)
  K) (h_ae : ∀ᵐ x ∂volume.restrict (volterraTriangle (Icc 0 T)), VolterraSliceBounds p η α K x) : ∃!
  U : TauCeti.HolderSpace ⟨α, hα.1.le⟩ (Icc 0 T) (Lp ℝ p (volume.restrict (Ioo 0 T))), ∀ᵐ t
  ∂volume.restrict (Icc 0 T), ∃ ht : t ∈ Icc 0 T, K t =ᵐ[volume.restrict (Ioo 0 T)]
  U.toBoundedContinuousFunction ⟨t, ht⟩ := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'; have hq0 : 0 <
    p.toReal := ENNReal.toReal_pos hp0 hp
  have hP_prod : ∀ᵐ x ∂volume.prod volume, x ∈ volterraTriangle (Icc 0 T) → VolterraSliceBounds p η
    α K x := by
    rw [← Measure.volume_eq_prod]; exact (ae_restrict_iff' (measurableSet_volterraTriangle
      measurableSet_Icc)).1 h_ae
  have hgood_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T ∧ K t =ᵐ[rIoo t T] 0 ∧ (∀ᵐ s ∂volume,
    s ∈ Icc 0 t → VolterraSliceBounds p η α K (t, s)) := by
    have hIoo_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioo 0 T := by
      rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [compl_mem_ae_iff.2 (measure_singleton
        (0 : ℝ)), compl_mem_ae_iff.2 (measure_singleton T)] with t ht0 htT ht; exact ⟨lt_of_le_of_ne
        ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
    filter_upwards [hIoo_ae, hK.ae_eq_zero_above measurableSet_Icc, ae_restrict_of_ae
      (Measure.ae_ae_of_ae_prod hP_prod)] with t htIoo hza hPt; refine ⟨htIoo,
      ae_restrict_of_ae_restrict_of_subset (s := Ioo t T) (t := Icc 0 T ∩ Ioi t) (fun _ hu ↦
      ⟨⟨(htIoo.1.trans hu.1).le, hu.2.le⟩, hu.1⟩) hza, hPt.mono fun s hs hst ↦ hs ⟨⟨htIoo.1.le,
      htIoo.2.le⟩, ⟨hst.1, hst.2.trans htIoo.2.le⟩, hst.2⟩⟩
  let D : Set ℝ := {t ∈ Icc 0 T | t ∈ Ioo 0 T ∧ K t =ᵐ[rIoo t T] 0 ∧ ∀ᵐ s ∂volume, s ∈ Icc 0 t →
    VolterraSliceBounds p η α K (t, s)}
  have hD_null : volume (Icc 0 T \ D) = 0 := null_diff_of_ae_restrict_Icc <| by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgood_ae] with t ht hgood using ⟨ht, hgood⟩
  have hKt_meas (t : ℝ) : Measurable (K t) := hK.1.of_uncurry_left; let inv1 (n : ℕ) : ℝ := 1 / ((n
    : ℝ) + 1)
  have hinv1 (n : ℕ) : 0 < inv1 n := by dsimp [inv1]; positivity
  have hMemLp_D (t : ℝ) (htD : t ∈ D) : MemLp (K t) p (rIoo 0 T) := by
    rcases htD with ⟨_, htIoo, hza, hPt⟩
    choose u hu_mem hu_notA using fun n : ℕ ↦ exists_good_point_in_Ioo (lt_min htIoo.1 (hinv1 n))
      (ae_iff.1 hPt)
    let fk (v : ℝ) : ℝ≥0∞ := ‖K t v‖ₑ ^ p.toReal
    have hbound_n (n : ℕ) : ∫⁻ v in Ioo (min t (inv1 n)) t, fk v ≤ ENNReal.ofReal (η * t ^ α) ^
      p.toReal := by
      have hun := hu_mem n; have hun_le : u n ≤ t := hun.2.le.trans (min_le_left _ _)
      have hP_un : VolterraSliceBounds p η α K (t, u n) := by
        by_contra hnot; exact hu_notA n fun h ↦ hnot (h ⟨hun.1.le, hun_le⟩)
      have heLp : eLpNorm (K t) p (rIoo (u n) t) ≤ ENNReal.ofReal (η * t ^ α) := by
        rw [← ENNReal.ofReal_toReal hP_un.1.1.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal
          (hP_un.1.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.2 hun_le) (by
          linarith [hun.1]) hα.1.le) hη.le))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hKt_meas t).aestronglyMeasurable] at heLp
      have hun_int : ∫⁻ v in Ioo (u n) t, fk v ≤ ENNReal.ofReal (η * t ^ α) ^ p.toReal := by
        simpa [fk, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq0.ne'] using ENNReal.rpow_le_rpow heLp
          hq0.le
      exact (lintegral_mono_set (Ioo_subset_Ioo_left hun.2.le)).trans hun_int
    let gn (n : ℕ) (v : ℝ) : ℝ≥0∞ := (Ioo (min t (inv1 n)) t).indicator fk v
    have hmono_gn : Monotone gn := fun m n hmn v ↦ by
      by_cases hv : v ∈ Ioo (min t (inv1 m)) t
      · have hle_mn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        have hv' := Ioo_subset_Ioo_left (min_le_min_left t (one_div_le_one_div_of_le (by positivity)
          hle_mn)) hv; simp only [gn, inv1, indicator_of_mem hv, indicator_of_mem hv', le_rfl]
      · simp only [gn, indicator_of_notMem hv, zero_le]
    have h0t : ∫⁻ v in Ioo 0 t, fk v ≤ ENNReal.ofReal (η * t ^ α) ^ p.toReal := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine (lintegral_mono fun v ↦ ?_).trans ((lintegral_iSup (fun _ ↦ ((hKt_meas
        t).eNorm.pow_const p.toReal).indicator measurableSet_Ioo) hmono_gn).trans_le (iSup_le fun n
        ↦ by simpa [gn, lintegral_indicator measurableSet_Ioo] using hbound_n n))
      by_cases hv : v ∈ Ioo 0 t
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioo.1 hv).1
        have hlt : min t (inv1 n) < v := (min_le_right _ _).trans_lt (by simpa [inv1] using hn)
        rw [indicator_of_mem hv]; exact le_iSup_of_le n (le_of_eq (indicator_of_mem (mem_Ioo.2 ⟨hlt,
          (mem_Ioo.1 hv).2⟩) fk).symm)
      · simp [indicator_of_notMem hv]
    have htT_zero : ∫⁻ v in Ioo t T, fk v = 0 := by
      have hae0 : fk =ᵐ[rIoo t T] 0 := hza.mono fun v hv ↦ by simp [fk, hv, ENNReal.zero_rpow_of_pos
        hq0]
      exact (lintegral_congr_ae hae0).trans lintegral_zero
    have h0T : ∫⁻ v in Ioo 0 T, fk v < ⊤ := by
      rw [← lintegral_split_Ioo htIoo.1.le htIoo.2.le, htT_zero, add_zero]; exact h0t.trans_lt
        (ENNReal.rpow_lt_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hKt_meas t).aestronglyMeasurable];
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h0T.ne
  let KLp (t : ℝ) (ht : t ∈ D) : Lp ℝ p (rIoo 0 T) := (hMemLp_D t ht).toLp (K t)
  have hdist_D_lt {s t : ℝ} (hsD : s ∈ D) (htD : t ∈ D) (hst : s < t) : dist (KLp t htD) (KLp s hsD)
    ≤ 2 * η * (t - s) ^ α := by
    let N : Set ℝ := {w | ¬ (w ∈ Icc 0 t → VolterraSliceBounds p η α K (t, w))} ∪ {w | ¬ (w ∈ Icc 0
      s → VolterraSliceBounds p η α K (s, w))} ∪ (Icc 0 T \ D); have hN0 := measure_union_null
      (measure_union_null (ae_iff.1 htD.2.2.2) (ae_iff.1 hsD.2.2.2)) hD_null
    choose u hu_mem hu_notN using fun n : ℕ ↦ exists_good_point_in_Ioo (sub_lt_self s (lt_min
      hsD.2.1.1 (hinv1 n))) hN0
    have hbound_n (n : ℕ) : dist (KLp t htD) (KLp s hsD) ≤ 2 * η * (t - u n) ^ α + 2 * η * (s - u n)
      ^ α := by
      have hun := hu_mem n; have hu0 : 0 < u n := by linarith [hun.1, min_le_left s (inv1 n)]
      have huD : u n ∈ D := by
        by_contra hnotD; exact hu_notN n (Or.inr ⟨⟨hu0.le, (hun.2.trans hst).le.trans htD.1.2⟩,
          hnotD⟩)
      have hPtu : VolterraSliceBounds p η α K (t, u n) := by
        by_contra hnot; exact hu_notN n (Or.inl (Or.inl fun h ↦ hnot (h ⟨hu0.le, (hun.2.trans
          hst).le⟩)))
      have hPsu : VolterraSliceBounds p η α K (s, u n) := by
        by_contra hnot; exact hu_notN n (Or.inl (Or.inr fun h ↦ hnot (h ⟨hu0.le, hun.2.le⟩)))
      have h1 : ‖KLp t htD - KLp (u n) huD‖ ≤ 2 * η * (t - u n) ^ α := by
        linarith [norm_toLp_sub_le_of_slices hu0.le (hun.2.trans hst).le htD.2.1.2.le htD.2.2.1
          huD.2.2.1 (hMemLp_D t htD) (hMemLp_D (u n) huD) hPtu.2 hPtu.1]
      have h2 : ‖KLp s hsD - KLp (u n) huD‖ ≤ 2 * η * (s - u n) ^ α := by
        linarith [norm_toLp_sub_le_of_slices hu0.le hun.2.le hsD.2.1.2.le hsD.2.2.1 huD.2.2.1
          (hMemLp_D s hsD) (hMemLp_D (u n) huD) hPsu.2 hPsu.1]
      rw [dist_eq_norm]; refine (norm_sub_le_norm_sub_add_norm_sub _ (KLp (u n) huD) _).trans ?_
      rw [norm_sub_rev (KLp (u n) huD)]; exact add_le_add h1 h2
    have hlow : Tendsto (fun n : ℕ ↦ s - inv1 n) atTop (𝓝 s) := by
      simpa [inv1] using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_tendsto : Tendsto u atTop (𝓝 s) := tendsto_of_tendsto_of_tendsto_of_le_of_le hlow
      tendsto_const_nhds (fun n ↦ by linarith [(hu_mem n).1, min_le_right s (inv1 n)]) fun n ↦
      (hu_mem n).2.le; have h1 := (tendsto_const_nhds (x := 2 * η)).mul (((tendsto_const_nhds (x :=
      t)).sub hu_tendsto).rpow_const (Or.inr hα.1.le))
    have h2 : Tendsto (fun n : ℕ ↦ 2 * η * (s - u n) ^ α) atTop (𝓝 0) := by
      simpa [sub_self, Real.zero_rpow hα.1.ne'] using (tendsto_const_nhds (x := 2 * η)).mul
        (((tendsto_const_nhds (x := s)).sub hu_tendsto).rpow_const (Or.inr hα.1.le))
    exact ge_of_tendsto (by simpa using h1.add h2) (Eventually.of_forall hbound_n)
  obtain ⟨U, hU_eq_on⟩ := exists_holderSpace_extend (S := {x : Icc 0 T | x.1 ∈ D})
    (dense_subtype_of_null_diff_Icc hT (sep_subset _ _) hD_null) (C := 2 * η) (by positivity) hα.1
    (fun x ↦ KLp x.1.1 x.2) fun x y ↦ by
      rcases lt_trichotomy x.1.1 y.1.1 with hlt | heq | hgt
      · rw [dist_comm (KLp x.1.1 x.2) (KLp y.1.1 y.2), dist_comm x y]
        simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hlt.le)] using hdist_D_lt
          x.2 y.2 hlt
      · simp [Subtype.ext (Subtype.ext heq : x.1 = y.1), Real.zero_rpow hα.1.ne']
      · simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hgt.le)] using hdist_D_lt
          y.2 x.2 hgt
  refine ⟨U, ⟨?_, fun V hV ↦ ?_⟩⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc, hgood_ae] with t ht hgood; exact ⟨ht,
      hU_eq_on ⟨⟨t, ht⟩, ⟨ht, hgood⟩⟩ ▸ (hMemLp_D t ⟨ht, hgood⟩).coeFn_toLp.symm⟩
  · let Vb := V.toBoundedContinuousFunction; let Ub := U.toBoundedContinuousFunction
    have hae_eq : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ ht : t ∈ Icc 0 T, Vb ⟨t, ht⟩ = Ub ⟨t, ht⟩ := by
      filter_upwards [hV, ae_restrict_mem measurableSet_Icc, hgood_ae] with t ⟨ht, hVt⟩ _ hgood
      exact ⟨ht, Lp.ext (hVt.symm.trans
        (hU_eq_on ⟨⟨t, ht⟩, ⟨ht, hgood⟩⟩ ▸ (hMemLp_D t ⟨ht, hgood⟩).coeFn_toLp.symm))⟩
    let E : Set ℝ := {t ∈ Icc 0 T | ∃ ht : t ∈ Icc 0 T, Vb ⟨t, ht⟩ = Ub ⟨t, ht⟩}; have hE_null :=
      null_diff_of_ae_restrict_Icc (D := E) (hae_eq.mono fun t ⟨ht, hVU⟩ ↦ ⟨ht, ht, hVU⟩); have
      hfun_eq : (Vb : Icc 0 T → _) = Ub := Continuous.ext_on (dense_subtype_of_null_diff_Icc hT
      (sep_subset _ _) hE_null) Vb.continuous Ub.continuous fun _ hx ↦ hx.2.choose_spec; exact
      TauCeti.HolderSpace.toBoundedContinuousFunction_injective (BoundedContinuousFunction.ext fun x
      ↦ congr_fun hfun_eq x)
/-- Pair version of `existsUnique_holder_rep_of_ae_volterra_bounds` for `(K₁, K₂)`. -/
theorem existsUnique_holder_rep_pair_of_ae_bounds {T η α : ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} (hT : 0 < T) (hη :
  0 < η) (hα : α ∈ Ioc 0 1) (hK₁ : IsVolterraKernel (Icc 0 T) K₁) (hK₂ : IsVolterraKernel (Icc 0 T)
  K₂) (h₁ : ∀ᵐ x ∂volume.restrict (volterraTriangle (Icc 0 T)), VolterraSliceBounds 1 η α K₁ x) (h₂
  : ∀ᵐ x ∂volume.restrict (volterraTriangle (Icc 0 T)), VolterraSliceBounds 2 η α K₂ x) : (∃! U₁ :
  TauCeti.HolderSpace ⟨α, hα.1.le⟩ (Icc 0 T) (Lp ℝ 1 (volume.restrict (Ioo 0 T))), ∀ᵐ t
  ∂volume.restrict (Icc 0 T), ∃ ht : t ∈ Icc 0 T, K₁ t =ᵐ[volume.restrict (Ioo 0 T)]
  U₁.toBoundedContinuousFunction ⟨t, ht⟩) ∧ (∃! U₂ : TauCeti.HolderSpace ⟨α, hα.1.le⟩ (Icc 0 T) (Lp
  ℝ 2 (volume.restrict (Ioo 0 T))), ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ ht : t ∈ Icc 0 T, K₂ t
  =ᵐ[volume.restrict (Ioo 0 T)] U₂.toBoundedContinuousFunction ⟨t, ht⟩) :=
  ⟨existsUnique_holder_rep_of_ae_volterra_bounds hT ENNReal.one_ne_top hη hα hK₁ h₁,
  existsUnique_holder_rep_of_ae_volterra_bounds hT ENNReal.ofNat_ne_top hη hα hK₂ h₂⟩
/-! ### Implication from convolution kernel assumptions to non-convolution assumptions -/
private lemma eLpNorm_convVolterraKernel_diag {k : ℝ → ℝ} (hk : Measurable k) {p : ℝ≥0∞} (hp0 : p ≠
  0) (hptop : p ≠ ⊤) {s t : ℝ} (hs : 0 ≤ s) : eLpNorm (convVolterraKernel k t) p (rIoo s t) =
  eLpNorm k p (rIoo 0 (t - s)) := by
  have hae : convVolterraKernel k t =ᵐ[rIoo s t] fun u ↦ k (t - u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; simp [convVolterraKernel, hs.trans
      (mem_Ioo.1 hu).1.le, (mem_Ioo.1 hu).2]
  have hm : Measurable fun u : ℝ ↦ k (t - u) := hk.comp (measurable_const.sub measurable_id); rw
    [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hk.aestronglyMeasurable]
  congr 1; simpa [sub_self] using lintegral_sub_left_Ioo (g := fun v ↦ ‖k v‖ₑ ^ p.toReal) t s t
private lemma memLp_and_continuous_convVolterraKernel {T η α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ →
  ℝ} (hk : Measurable k) (hT : 0 < T) (hp : p ≠ ⊤) (hη : 0 < η) (hα : α ∈ Ioc 0 1) (hmono :
  IsAENonnegAntitoneOn k (Ioi 0)) (hbound : ∀ r ∈ Icc 0 T, MemLpSlice k p 0 r (η * r ^ α)) : (∀ s t,
  0 ≤ s → s ≤ t → t ≤ T → MemLpSlice (convVolterraKernel k t) p s t (η * (t - s) ^ α)) ∧ (∀ s t, 0 ≤
  s → s ≤ t → t ≤ T → MemLpSlice (fun u ↦ convVolterraKernel k t u - convVolterraKernel k s u) p 0 s
  (η * (t - s) ^ α)) ∧ HasContinuousLpRep T p (convVolterraKernel k) := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hdiag (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) : MemLpSlice (convVolterraKernel k
    t) p s t (η * (t - s) ^ α) := by
    rcases hbound (t - s) ⟨sub_nonneg.2 hst, by linarith⟩ with ⟨hmem, hle⟩; have heq :=
      eLpNorm_convVolterraKernel_diag (t := t) hk hp0 hp hs; exact ⟨memLp_iff.2 (heq ▸
      hmem.eLpNorm_lt_top), heq ▸ hle⟩
  have hinc (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) : MemLpSlice (fun u ↦
    convVolterraKernel k t u - convVolterraKernel k s u) p 0 s (η * (t - s) ^ α) := by
    have hae : (fun u ↦ convVolterraKernel k t u - convVolterraKernel k s u) =ᵐ[rIoo 0 s] fun u ↦ k
      (t - u) - k (s - u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; rw [mem_Ioo] at hu; simp
        [convVolterraKernel, hu.1.le, hu.2, hu.2.trans_le hst]
    have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp; rcases
      memLp_and_eLpNorm_conv_increment_le hq (hp_eq.symm ▸ (hbound T ⟨hT.le, le_rfl⟩).1) (hmono.mono
      Ioo_subset_Ioi_self) hs hst htT with ⟨hmem, hle⟩; rw [hp_eq] at hmem hle; exact ⟨hmem.ae_eq
      hae.symm, (eLpNorm_congr_ae hae ▸ hle).trans (hbound (t - s) ⟨sub_nonneg.2 hst, by
      linarith⟩).2⟩
  have hzero_above (t : ℝ) : convVolterraKernel k t =ᵐ[rIoo t T] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; simp [convVolterraKernel,
      not_lt_of_gt (mem_Ioo.1 hu).1]
  have hMem0T (t : Icc 0 T) : MemLp (convVolterraKernel k t.1) p (rIoo 0 T) := by
    have heLp := eLpNorm_diff_split_volterra (f := convVolterraKernel k t.1) (g := 0) hp1 le_rfl
      t.2.1 t.2.2 (hzero_above t.1) (Eventually.of_forall fun _ ↦ rfl)
    simp only [rIoo, Pi.zero_apply, sub_zero, Ioo_self, Measure.restrict_empty,
      eLpNorm_measure_zero, zero_add] at heLp
    exact memLp_iff.2 (heLp.trans_lt (hdiag 0 t.1 le_rfl t.2.1 t.2.2).1.eLpNorm_lt_top)
  let ufun : Icc 0 T → Lp ℝ p (rIoo 0 T) := fun t ↦ (hMem0T t).toLp (convVolterraKernel k t.1)
  have hdist (x y : Icc 0 T) : dist (ufun x) (ufun y) ≤ 2 * η * dist x y ^ α := by
    wlog hxy : x.1 ≤ y.1 generalizing x y
    · rw [dist_comm (ufun x), dist_comm x y]; exact this y x (le_of_not_ge hxy)
    rw [dist_comm (ufun x), dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.2
      hxy), neg_sub]; linarith [norm_toLp_sub_le_of_slices x.2.1 hxy y.2.2 (hzero_above y.1)
      (hzero_above x.1) (hMem0T y) (hMem0T x) (hinc x.1 y.1 x.2.1 hxy y.2.2) (hdiag x.1 y.1 x.2.1
      hxy y.2.2)]
  exact ⟨hdiag, hinc, ⟨ufun, (holderWith_of_dist_le (by positivity) hα.1.le hdist).continuous hα.1⟩,
    fun t ↦ (hMem0T t).coeFn_toLp.symm⟩
/-- `HasUnifConvKernelApprox` implies `HasUnifNonConvKernelApprox` with the same `(η_T, α_T)`. -/
theorem hasUnifNonConvKernelApprox_convVolterraKernel {Ξ : Type*} {kHat₁ kHat₂ : Ξ → ℝ → ℝ} {η α : ℝ
  → ℝ} (h : HasUnifConvKernelApprox kHat₁ kHat₂ η α) : HasUnifNonConvKernelApprox (fun ξ ↦
  convVolterraKernel (kHat₁ ξ)) (fun ξ ↦ convVolterraKernel (kHat₂ ξ)) η α := by
  rcases h with ⟨kBar₁, kBar₂, hne, hkHat, hkB1_m, hkB2_m, hkB_nn, hkB1_anti, hkB2_anti, hmaj, hB⟩;
    refine ⟨convVolterraKernel kBar₁, convVolterraKernel kBar₂, hne, fun ξ ↦
    ⟨isVolterraKernel_convVolterraKernel (hkHat ξ).1 _, isVolterraKernel_convVolterraKernel (hkHat
    ξ).2.1 _⟩, isVolterraKernel_convVolterraKernel hkB1_m _, isVolterraKernel_convVolterraKernel
    hkB2_m _, fun t s _ _ ↦ ⟨?_, ?_⟩, fun T hT ↦ ?_⟩
  · rw [convVolterraKernel_apply]; split_ifs with hc
    exacts [(hkB_nn (t - s) (sub_pos.2 hc.2)).1, le_rfl]
  · rw [convVolterraKernel_apply]; split_ifs with hc
    exacts [(hkB_nn (t - s) (sub_pos.2 hc.2)).2, le_rfl]
  · rcases hB T hT with ⟨hη, hα, hBT⟩; obtain ⟨hdiag1, _, hU1⟩ :=
      memLp_and_continuous_convVolterraKernel (p := 1) hkB1_m hT ENNReal.one_ne_top hη hα
      (isAENonnegAntitoneOn_of_antitoneOn (fun x hx ↦ (hkB_nn x hx).1) hkB1_anti) fun r hr ↦ (hBT r
      hr).1; obtain ⟨hdiag2, _, hU2⟩ := memLp_and_continuous_convVolterraKernel (p := 2) hkB2_m hT
      ENNReal.ofNat_ne_top hη hα (isAENonnegAntitoneOn_of_antitoneOn (fun x hx ↦ (hkB_nn x hx).2)
      hkB2_anti) fun r hr ↦ (hBT r hr).2
    have hae_le {k kB : ℝ → ℝ} (hk_m : Measurable k) (hkB_m : Measurable kB) (hmono :
      IsAENonnegAntitoneOn k (Ioi 0)) (hle : ∀ᵐ x ∂volume.restrict (Ioi 0), k x ≤ kB x) : (∀ᵐ x
      ∂volume.restrict (Ioi 0), 0 ≤ k x ∧ k x ≤ kB x) ∧ MajorizesOnTriangle T (convVolterraKernel k)
      (convVolterraKernel kB) := by
      rcases hmono with ⟨A, _, hA0, hnn, _⟩
      have hae_Ioi : ∀ᵐ x ∂volume.restrict (Ioi 0), 0 ≤ k x ∧ k x ≤ kB x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (compl_mem_ae_iff.2
          hA0), hle] with x hx hxA hkx; exact ⟨hnn x ⟨hx, hxA⟩, hkx⟩
      refine ⟨hae_Ioi, ?_⟩; have hall := (ae_restrict_iff' measurableSet_Ioi).1 hae_Ioi
      have hmeas_set : MeasurableSet {p : ℝ × ℝ | p ∈ volterraTriangle (Icc 0 T) →
        |convVolterraKernel k p.1 p.2| ≤ convVolterraKernel kB p.1 p.2} := by
        convert (measurableSet_volterraTriangle (J := Icc 0 T) measurableSet_Icc).compl.union
          (measurableSet_le (isVolterraKernel_convVolterraKernel hk_m (Ici 0)).1.norm
          (isVolterraKernel_convVolterraKernel hkB_m (Ici 0)).1) using 1
        ext ⟨t, s⟩; simp [imp_iff_not_or]
      dsimp only [MajorizesOnTriangle]; rw [ae_restrict_iff' (measurableSet_volterraTriangle
        measurableSet_Icc), Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas_set]
      exact Eventually.of_forall fun t ↦ by
        filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
          hall] with s hs hp; by_cases hst : s < t
        · rcases hs (sub_pos.2 hst) with ⟨h0, h1⟩; simp [convVolterraKernel, (mem_Icc.1
            (mem_volterraTriangle_iff.1 hp).2.1).1, hst, abs_of_nonneg h0, h1]
        · simp [convVolterraKernel, hst]
    have hkB {k kB : ℝ → ℝ} (hk_m : Measurable k) (p : ℝ≥0∞) {B : ℝ} (hae : ∀ᵐ x ∂volume.restrict
      (Ioi 0), 0 ≤ k x ∧ k x ≤ kB x) {r : ℝ} (hB_r : MemLpSlice kB p 0 r B) : MemLpSlice k p 0 r B
      := by
      have hnorm_le : ∀ᵐ x ∂rIoo 0 r, ‖k x‖ ≤ ‖kB x‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hae] with x ⟨h0,
          h1⟩; rwa [Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans h1)]
      have heLp := eLpNorm_mono_ae (p := p) hk_m.aestronglyMeasurable hnorm_le; exact ⟨memLp_iff.2
        (heLp.trans_lt hB_r.1.eLpNorm_lt_top), (ENNReal.toReal_mono hB_r.1.eLpNorm_ne_top
        heLp).trans hB_r.2⟩
    have hξ1 (ξ : Ξ) := hae_le (hkHat ξ).1 hkB1_m (hkHat ξ).2.2.1 (hmaj ξ).1; have hξ2 (ξ : Ξ) :=
      hae_le (hkHat ξ).2.1 hkB2_m (hkHat ξ).2.2.2 (hmaj ξ).2; refine ⟨hη, hα, fun ξ ↦ ⟨(hξ1 ξ).2,
      (hξ2 ξ).2⟩, hU1, hU2, fun s t hs hst htT ↦ ⟨hdiag1 s t hs hst htT, hdiag2 s t hs hst htT⟩, fun
      ξ s t hs hst htT ↦ ⟨(memLp_and_continuous_convVolterraKernel (p := 1) (hkHat ξ).1 hT
      ENNReal.one_ne_top hη hα (hkHat ξ).2.2.1 fun r hr ↦ hkB (hkHat ξ).1 1 (hξ1 ξ).1 (hBT r
      hr).1).2.1 s t hs hst htT, (memLp_and_continuous_convVolterraKernel (p := 2) (hkHat ξ).2.1 hT
      ENNReal.ofNat_ne_top hη hα (hkHat ξ).2.2.2 fun r hr ↦ hkB (hkHat ξ).2.1 2 (hξ2 ξ).1 (hBT r
      hr).2).2.1 s t hs hst htT⟩⟩
/-- `HasConvKernelBounds` implies `HasNonConvKernelBounds` with the exact same `(η_T, α_T)`. -/
theorem hasNonConvKernelBounds_convVolterraKernel {k₁ k₂ : ℝ → ℝ} {η α : ℝ → ℝ} (h :
  HasConvKernelBounds k₁ k₂ η α) : HasNonConvKernelBounds (convVolterraKernel k₁)
  (convVolterraKernel k₂) η α := by
  rcases h with ⟨hk₁_m, hk₂_m, hmono₁, hmono₂, hB⟩; have h1 (T : ℝ) (hT : 0 < T) :=
    memLp_and_continuous_convVolterraKernel (p := 1) hk₁_m hT ENNReal.one_ne_top (hB T hT).1 (hB T
    hT).2.1 hmono₁ fun r hr ↦ ((hB T hT).2.2 r hr).1; have h2 (T : ℝ) (hT : 0 < T) :=
    memLp_and_continuous_convVolterraKernel (p := 2) hk₂_m hT ENNReal.ofNat_ne_top (hB T hT).1 (hB T
    hT).2.1 hmono₂ fun r hr ↦ ((hB T hT).2.2 r hr).2; exact ⟨⟨isVolterraKernel_convVolterraKernel
    hk₁_m _, isVolterraKernel_convVolterraKernel hk₂_m _, fun T hT ↦ ⟨(hB T hT).1, (hB T hT).2.1,
    fun s t hs hst htT ↦ ⟨(h1 T hT).1 s t hs hst htT, (h2 T hT).1 s t hs hst htT⟩⟩⟩, fun T hT s t hs
    hst htT ↦ ⟨(h1 T hT).2.1 s t hs hst htT, (h2 T hT).2.1 s t hs hst htT⟩⟩

end Papers.arxiv_2609_17472
