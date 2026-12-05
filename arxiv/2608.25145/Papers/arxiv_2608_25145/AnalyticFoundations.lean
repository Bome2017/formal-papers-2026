module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Mroueh, "Barycentric Weak
   Inner-Product Gromov-Wasserstein", arXiv:2608.25145v1, https://arxiv.org/abs/2608.25145v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.Minimax.SionMinimax
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2608_25145.Defs
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Analytic Foundations, Moment Bounds, and Reference Variational Theorems

This module formalizes Appendix A (*Weak compactness and the direct method*), shared moment-matrix
Cauchy–Schwarz and Fenchel identities on the outer matrix balls $\mathcal{A}_2(\mu, \nu)$ and
$\mathcal{B}_2(\nu)$, and Appendix F (*Reference theorems used*: Strassen's martingale
characterization, Danskin's envelope theorem, and Sion's minimax theorem) for `arXiv:2608.25145`,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.25145».TendstoWeak`, `Papers.«arxiv-2608.25145».IsWeaklyCompact`,
  `Papers.«arxiv-2608.25145».IsWeaklyClosed`, `Papers.«arxiv-2608.25145».IsWeaklyLSCOn`:
  weak convergence $h_n \rightharpoonup h$, weak compactness, weak closedness, and weak lower
  semicontinuity on real Banach and Hilbert spaces (`\label{def:app-weak-compactness}`).
- `Papers.«arxiv-2608.25145».tendstoWeak_iff_forall_dual`,
  `Papers.«arxiv-2608.25145».isWeaklyCompact_iff_seq`,
  `Papers.«arxiv-2608.25145».tendstoWeak_hilbert_iff`,
  `Papers.«arxiv-2608.25145».tendstoWeak_lp_iff_integral`,
  `Papers.«arxiv-2608.25145».isWeaklyLSCOn_iff_sublevel_weaklyClosed`,
  `Papers.«arxiv-2608.25145».isWeaklyLSCOn_liminf_le`: Eberlein–Šmulian sequential characterization,
  Hilbert and $L^2(\mu; \mathbb{R}^{d_y})$ inner-product characterizations, sublevel-set
  equivalence, and sequential liminf inequality (`\label{def:app-weak-compactness}`).
- `Papers.«arxiv-2608.25145».isWeaklyClosed_of_isClosed_of_convex`,
  `Papers.«arxiv-2608.25145».isWeaklyLSCOn_of_continuousOn_of_convexOn`,
  `Papers.«arxiv-2608.25145».surjective_inclusionInDoubleDual_hilbert`,
  `Papers.«arxiv-2608.25145».direct_method_reflexive`,
  `Papers.«arxiv-2608.25145».direct_method_reflexive_real`: Mazur weak closedness, Hilbert
  reflexivity, and the direct method of the calculus of variations in reflexive Banach spaces
  (`\label{thm:app-direct-method}`).
- `Papers.«arxiv-2608.25145».posSemidef_frobenius_norm_le_trace`,
  `Papers.«arxiv-2608.25145».frobNorm_mapSecondMoment_le_integral`,
  `Papers.«arxiv-2608.25145».frobNorm_mapCrossMoment_le`,
  `Papers.«arxiv-2608.25145».frobNorm_couplingCrossMoment_le`,
  `Papers.«arxiv-2608.25145».fenchel_outerBallA`,
  `Papers.«arxiv-2608.25145».fenchel_outerBallB`,
  `Papers.«arxiv-2608.25145».integral_unregCost_eq_inner_moments`: Frobenius trace and
  Cauchy–Schwarz bounds on moment matrices, compactness/convexity of $\mathcal{A}_2$ and
  $\mathcal{B}_2$ (`isCompact_outerBallA`, `convex_outerBallA`, `isCompact_outerBallB`,
  `convex_outerBallB`), and exact constrained Fenchel identities (`\label{eq:ridge-outer-domains}`,
  `\label{eq:moment-fenchel-identities}`).
- `Papers.«arxiv-2608.25145».strassen_characterization`,
  `Papers.«arxiv-2608.25145».danskin_dirDeriv_max`,
  `Papers.«arxiv-2608.25145».danskin_dirDeriv_min`,
  `Papers.«arxiv-2608.25145».danskin_hasGradientAt_max`,
  `Papers.«arxiv-2608.25145».danskin_hasGradientAt_min`,
  `Papers.«arxiv-2608.25145».sion_minimax`,
  `Papers.«arxiv-2608.25145».sion_minimax_ereal`: Strassen's three-way martingale characterization,
  Danskin's directional and Fréchet envelope theorem, and Sion's minimax theorem
  (`\label{thm:strassen}`, `\label{thm:danskin-envelope}`, `\label{subsec:sion}`).

## Source correspondence

- `proofs_appendix_v_4.tex`:
  `\label{def:app-weak-compactness}` (lines 17–48) and `\label{thm:app-direct-method}`
  (lines 54–72).
- `main.tex`:
  `\label{thm:strassen}` / `\label{subsec:strassen}` (lines 889–902, 3842–3942),
  `\label{thm:danskin-envelope}` (lines 3950–4004), and `\label{subsec:sion}` (lines 4015–4071).

-/

public section

noncomputable section

namespace Papers.arxiv_2608_25145

open MeasureTheory ProbabilityTheory Set Filter Topology NormedSpace
open scoped ENNReal NNReal RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Appendix A: Weak convergence, weak compactness, and the direct method -/

/-- Weak convergence $u_n \rightharpoonup h$ in a real topological vector space $E$: convergence of
`toWeakSpace ℝ E (u n)` to `toWeakSpace ℝ E h` in `WeakSpace ℝ E`. -/
def TendstoWeak {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (u : ℕ → E) (h : E) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E h))

/-- Definitional formula for `TendstoWeak`. -/
lemma tendstoWeak_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (u : ℕ → E) (h : E) :
    TendstoWeak u h = Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E h)) := by
  rfl

/-- Dual-pairing characterization of weak convergence in a real normed space:
$u_n \rightharpoonup h$ if and only if $\ell(u_n) \to \ell(h)$ for every $\ell \in E^*$. -/
theorem tendstoWeak_iff_forall_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {h : E} :
    TendstoWeak u h ↔ ∀ ℓ : StrongDual ℝ E, Tendsto (fun n ↦ ℓ (u n)) atTop (𝓝 (ℓ h)) := by
  rw [tendstoWeak_def]
  exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto

/-- Weak compactness of $K \subset E$, i.e., compactness of `toWeakSpace ℝ E '' K` in the weak
topology $\sigma(E, E^*)$. -/
def IsWeaklyCompact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Prop :=
  IsCompact (toWeakSpace ℝ E '' K)

/-- Definitional formula for `IsWeaklyCompact`. -/
lemma isWeaklyCompact_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) :
    IsWeaklyCompact K = IsCompact (toWeakSpace ℝ E '' K) := by rfl

/-- Weak closedness of $K \subset E$, i.e., closedness of `toWeakSpace ℝ E '' K` in
$\sigma(E, E^*)$. -/
def IsWeaklyClosed {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Prop :=
  IsClosed (toWeakSpace ℝ E '' K)

/-- Definitional formula for `IsWeaklyClosed`. -/
lemma isWeaklyClosed_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) :
    IsWeaklyClosed K = IsClosed (toWeakSpace ℝ E '' K) := by rfl

/-- Eberlein–Šmulian sequential characterization of weak compactness in a real Banach space:
$K \subset E$ is weakly compact if and only if every sequence in $K$ admits a weakly convergent
subsequence whose limit belongs to $K$. -/
theorem isWeaklyCompact_iff_seq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} :
    IsWeaklyCompact K ↔
      ∀ u : ℕ → E, (∀ n, u n ∈ K) →
        ∃ h ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoWeak (u ∘ σ) h := by
  rw [isWeaklyCompact_def, TauCeti.isCompact_toWeakSpace_iff_isSeqCompact]
  constructor
  · intro hseq u hu
    obtain ⟨w, hwK, σ, hσ, hlim⟩ := hseq fun n ↦ mem_image_of_mem _ (hu n)
    obtain ⟨h, hhK, rfl⟩ := hwK
    exact ⟨h, hhK, σ, hσ, hlim⟩
  · intro hseq v hv
    choose u huK hu_eq using hv
    obtain ⟨h, hhK, σ, hσ, hlim⟩ := hseq u huK
    rw [tendstoWeak_def] at hlim
    refine ⟨toWeakSpace ℝ E h, mem_image_of_mem _ hhK, σ, hσ, ?_⟩
    simpa only [Function.comp_def, hu_eq] using hlim

/-- Riesz inner-product characterization of weak convergence in a real Hilbert space:
$u_n \rightharpoonup h$ if and only if $\langle g, u_n \rangle \to \langle g, h \rangle$ for every
$g \in H$. -/
theorem tendstoWeak_hilbert_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {u : ℕ → H} {h : H} :
    TendstoWeak u h ↔ ∀ g : H, Tendsto (fun n ↦ ⟪g, u n⟫) atTop (𝓝 ⟪g, h⟫) := by
  rw [tendstoWeak_iff_forall_dual]
  constructor
  · intro hd g
    simpa [InnerProductSpace.toDual_apply_apply] using hd (InnerProductSpace.toDual ℝ H g)
  · intro hg ℓ
    have hℓ := hg ((InnerProductSpace.toDual ℝ H).symm ℓ)
    simpa only [InnerProductSpace.toDual_symm_apply] using hℓ

/-- Inner-product integral characterization of weak convergence in $L^2(\mu; \mathbb{R}^{d_y})$:
$m_n \rightharpoonup m$ if and only if
$\int \langle g(x), m_n(x) \rangle \, d\mu(x) \to \int \langle g(x), m(x) \rangle \, d\mu(x)$ for
every $g \in L^2(\mu; \mathbb{R}^{d_y})$. -/
theorem tendstoWeak_lp_iff_integral {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {u : ℕ → Lp (Eucl dy) 2 μ} {m : Lp (Eucl dy) 2 μ} :
    TendstoWeak u m ↔
      ∀ g : Lp (Eucl dy) 2 μ,
        Tendsto (fun n ↦ ∫ x, ⟪g x, u n x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g x, m x⟫ ∂μ)) := by
  rw [tendstoWeak_hilbert_iff]
  simp only [L2.inner_def]

private lemma lowerSemicontinuousOn_iff_isClosed_sublevel
    {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    {s : Set α} (hs : IsClosed s) {f : α → β} :
    LowerSemicontinuousOn f s ↔ ∀ r : β, IsClosed (s ∩ { x | f x ≤ r }) := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  constructor
  · intro h r
    obtain ⟨v, hv, heq⟩ := h r
    have hpre : s ∩ { x | f x ≤ r } = s ∩ f ⁻¹' Set.Iic r := rfl
    rw [hpre, heq]
    exact hs.inter hv
  · intro h r
    refine ⟨s ∩ { x | f x ≤ r }, h r, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, Set.mem_ofPred_eq]
    tauto

/-- Weak lower semicontinuity of an extended-real functional $F : E \to [-\infty, +\infty]$ on
$K \subset E$, formulated via lower semicontinuity on `toWeakSpace ℝ E '' K` (equivalently, all
relative sublevel sets in $K$ are weakly closed). -/
def IsWeaklyLSCOn {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : E → EReal) (K : Set E) : Prop :=
  LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ F ((toWeakSpace ℝ E).symm w))
    (toWeakSpace ℝ E '' K)

/-- Definitional formula for `IsWeaklyLSCOn`. -/
lemma isWeaklyLSCOn_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : E → EReal) (K : Set E) :
    IsWeaklyLSCOn F K =
      LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ F ((toWeakSpace ℝ E).symm w))
        (toWeakSpace ℝ E '' K) := by rfl

/-- Sublevel-set characterization of `IsWeaklyLSCOn` when $K$ is weakly closed: every sublevel set
$\{ h \in K : F(h) \le r \}$ is weakly closed. -/
theorem isWeaklyLSCOn_iff_sublevel_weaklyClosed {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {F : E → EReal} {K : Set E} (hK : IsWeaklyClosed K) :
    IsWeaklyLSCOn F K ↔ ∀ r : EReal, IsWeaklyClosed { h ∈ K | F h ≤ r } := by
  rw [isWeaklyLSCOn_def, lowerSemicontinuousOn_iff_isClosed_sublevel hK]
  refine forall_congr' fun r ↦ ?_
  have himg : (toWeakSpace ℝ E '' K) ∩
      { w : WeakSpace ℝ E | F ((toWeakSpace ℝ E).symm w) ≤ r } =
      toWeakSpace ℝ E '' { x ∈ K | F x ≤ r } := by
    ext w
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hle⟩
      exact ⟨x, ⟨hxK, by simpa using hle⟩, rfl⟩
    · rintro ⟨x, ⟨hxK, hle⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hxK, by simpa using hle⟩
  rw [isWeaklyClosed_def, himg]

private lemma exists_ereal_between {x y : EReal} (hxy : x < y) : ∃ b : EReal, x < b ∧ b < y := by
  induction x <;> induction y
  · exact absurd hxy (lt_irrefl _)
  · rename_i r
    exact ⟨((r - 1 : ℝ) : EReal), EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · exact ⟨(0 : EReal), EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
  · exact absurd hxy (not_lt_of_ge bot_le)
  · rename_i r s
    have hrs : r < s := EReal.coe_lt_coe_iff.mp hxy
    exact ⟨(((r + s) / 2 : ℝ) : EReal), EReal.coe_lt_coe_iff.mpr (by linarith),
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · rename_i r
    exact ⟨((r + 1 : ℝ) : EReal), EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  · exact absurd hxy (not_lt_of_ge le_top)
  · exact absurd hxy (not_lt_of_ge le_top)
  · exact absurd hxy (lt_irrefl _)

/-- Sequential liminf inequality for a weakly lower semicontinuous functional: if
$u_n \in K$, $u_n \rightharpoonup h \in K$, and `IsWeaklyLSCOn F K`, then
$F(h) \le \liminf_{n \to \infty} F(u_n)$. -/
theorem isWeaklyLSCOn_liminf_le {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {F : E → EReal} {K : Set E} (hF : IsWeaklyLSCOn F K) {u : ℕ → E} {h : E}
    (huK : ∀ n, u n ∈ K) (hhK : h ∈ K) (hlim : TendstoWeak u h) :
    F h ≤ liminf (fun n ↦ F (u n)) atTop := by
  have hw := hF (toWeakSpace ℝ E h) (mem_image_of_mem _ hhK)
  have htend : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop
      (𝓝[toWeakSpace ℝ E '' K] (toWeakSpace ℝ E h)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Filter.Eventually.of_forall fun n ↦ mem_image_of_mem _ (huK n))
  by_contra hnot
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_ereal_between (not_le.mp hnot)
  have hlt := hw b (by simpa using hb_lt)
  have hev : ∀ᶠ n in atTop, b ≤ F (u n) :=
    (htend.eventually hlt).mono fun n hn ↦ by simpa using hn.le
  have hle : b ≤ liminf (fun n ↦ F (u n)) atTop :=
    le_liminf_of_le ⟨⊤, by simp⟩ hev
  exact not_le_of_gt hb_gt hle

/-- Mazur's theorem on weak closedness: every norm-closed convex subset of a real normed space is
weakly closed. -/
theorem isWeaklyClosed_of_isClosed_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    IsWeaklyClosed K := by
  rw [isWeaklyClosed_def, ← hclosed.closure_eq, hconv.toWeakSpace_closure ℝ]
  exact isClosed_closure

/-- Every norm-lower-semicontinuous convex real-valued functional on a norm-closed convex subset $K$
is weakly lower semicontinuous on $K$. -/
theorem isWeaklyLSCOn_of_lowerSemicontinuousOn_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {f : E → ℝ} (hf_lsc : LowerSemicontinuousOn f K) (hf_conv : ConvexOn ℝ K f) :
    LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' K) := by
  rw [lowerSemicontinuousOn_iff_isClosed_sublevel
    (isWeaklyClosed_of_isClosed_of_convex hK_closed hK_conv)]
  intro r
  have hsub_closed : IsClosed { x ∈ K | f x ≤ r } :=
    (lowerSemicontinuousOn_iff_isClosed_sublevel hK_closed).mp hf_lsc r
  have hsub_conv : Convex ℝ { x ∈ K | f x ≤ r } := hf_conv.convex_le r
  have himg : (toWeakSpace ℝ E '' K) ∩
      { w : WeakSpace ℝ E | f ((toWeakSpace ℝ E).symm w) ≤ r } =
      toWeakSpace ℝ E '' { x ∈ K | f x ≤ r } := by
    ext w
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hle⟩
      exact ⟨x, ⟨hxK, by simpa using hle⟩, rfl⟩
    · rintro ⟨x, ⟨hxK, hle⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hxK, by simpa using hle⟩
  rw [himg]
  exact isWeaklyClosed_of_isClosed_of_convex hsub_closed hsub_conv

/-- Every norm-continuous convex real-valued functional on a norm-closed convex subset $K$ is
weakly lower semicontinuous on $K$. -/
theorem isWeaklyLSCOn_of_continuousOn_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {f : E → ℝ} (hf_cont : ContinuousOn f K) (hf_conv : ConvexOn ℝ K f) :
    LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' K) :=
  isWeaklyLSCOn_of_lowerSemicontinuousOn_of_convexOn hK_closed hK_conv
    hf_cont.lowerSemicontinuousOn hf_conv

/-- Every real Hilbert space is reflexive (`Surjective (inclusionInDoubleDual ℝ H)`). -/
theorem surjective_inclusionInDoubleDual_hilbert (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H
  let φ : StrongDual ℝ H := Φ.comp e.toLinearIsometry.toContinuousLinearMap
  refine ⟨e.symm φ, ?_⟩
  ext ℓ
  have heℓ : e (e.symm ℓ) = ℓ := e.apply_symm_apply ℓ
  calc inclusionInDoubleDual ℝ H (e.symm φ) ℓ
      = ℓ (e.symm φ) := rfl
    _ = ⟪e.symm ℓ, e.symm φ⟫ := (InnerProductSpace.toDual_symm_apply).symm
    _ = ⟪e.symm φ, e.symm ℓ⟫ := real_inner_comm _ _
    _ = φ (e.symm ℓ) := InnerProductSpace.toDual_symm_apply
    _ = Φ (e (e.symm ℓ)) := rfl
    _ = Φ ℓ := congrArg Φ heℓ

/-- Direct method of the calculus of variations in a reflexive Banach space: if $E$ is reflexive,
$K \subset E$ is nonempty, weakly closed, and norm bounded, and $F : E \to (-\infty, +\infty]$ is
proper on $K$ ($\exists h_0 \in K, F(h_0) < +\infty$), bounded below by a finite constant on $K$,
and weakly lower semicontinuous on $K$, then $K$ is weakly compact and $F$ attains a finite minimum
on $K$. -/
theorem direct_method_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (inclusionInDoubleDual ℝ E))
    {K : Set E} (hK_ne : K.Nonempty) (hK_wclosed : IsWeaklyClosed K)
    (hK_bdd : Bornology.IsBounded K) {F : E → EReal}
    (hproper : ∃ h₀ ∈ K, F h₀ < ⊤)
    (hbdd : ∃ c : ℝ, ∀ h ∈ K, (c : EReal) ≤ F h)
    (hlsc : IsWeaklyLSCOn F K) :
    IsWeaklyCompact K ∧ ∃ hStar ∈ K, IsMinOn F K hStar ∧ ∃ v : ℝ, F hStar = (v : EReal) := by
  have hcomp : IsWeaklyCompact K := by
    obtain ⟨r, hr⟩ := hK_bdd.subset_closedBall (0 : E)
    exact (TauCeti.isCompact_toWeakSpace_closedBall hE 0 r).of_isClosed_subset hK_wclosed
      (Set.image_mono hr)
  refine ⟨hcomp, ?_⟩
  obtain ⟨wStar, hwK, hwMin⟩ :=
    hlsc.exists_isMinOn (hK_ne.image (toWeakSpace ℝ E)) hcomp
  obtain ⟨hStar, hhK, rfl⟩ := hwK
  have hmin : IsMinOn F K hStar := by
    rw [isMinOn_iff]
    intro x hx
    have hwx : F ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E hStar)) ≤
        F ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x)) :=
      isMinOn_iff.mp hwMin _ (mem_image_of_mem (toWeakSpace ℝ E) hx)
    simpa only [LinearEquiv.symm_apply_apply] using hwx
  obtain ⟨h₀, hh₀K, hh₀top⟩ := hproper
  obtain ⟨c, hc⟩ := hbdd
  have htop : F hStar < ⊤ := (isMinOn_iff.mp hmin h₀ hh₀K).trans_lt hh₀top
  have hbot : F hStar ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (hc hStar hhK)
  lift F hStar to ℝ using ⟨htop.ne, hbot⟩ with v hv
  exact ⟨hStar, hhK, hmin, v, hv.symm⟩

/-- Real-valued specialization of the reflexive direct method: any real-valued weakly lower
semicontinuous functional on a nonempty, weakly closed, norm-bounded subset $K$ of a reflexive
Banach space is bounded below on $K$ and attains its minimum on $K$. -/
theorem direct_method_reflexive_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Function.Surjective (inclusionInDoubleDual ℝ E))
    {K : Set E} (hK_ne : K.Nonempty) (hK_wclosed : IsWeaklyClosed K)
    (hK_bdd : Bornology.IsBounded K) {f : E → ℝ}
    (hlsc : LowerSemicontinuousOn (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w))
      (toWeakSpace ℝ E '' K)) :
    IsWeaklyCompact K ∧ BddBelow (f '' K) ∧ ∃ hStar ∈ K, IsMinOn f K hStar := by
  have hcomp : IsWeaklyCompact K := by
    obtain ⟨r, hr⟩ := hK_bdd.subset_closedBall (0 : E)
    exact (TauCeti.isCompact_toWeakSpace_closedBall hE 0 r).of_isClosed_subset hK_wclosed
      (Set.image_mono hr)
  obtain ⟨wStar, hwK, hwMin⟩ :=
    hlsc.exists_isMinOn (hK_ne.image (toWeakSpace ℝ E)) hcomp
  obtain ⟨hStar, hhK, rfl⟩ := hwK
  have hmin : IsMinOn f K hStar := by
    rw [isMinOn_iff]
    intro x hx
    have hwx : f ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E hStar)) ≤
        f ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x)) :=
      isMinOn_iff.mp hwMin _ (mem_image_of_mem (toWeakSpace ℝ E) hx)
    simpa only [LinearEquiv.symm_apply_apply] using hwx
  refine ⟨hcomp, ⟨f hStar, ?_⟩, hStar, hhK, hmin⟩
  rintro _ ⟨x, hx, rfl⟩
  exact isMinOn_iff.mp hmin x hx

/-! ### Moment matrix bounds, outer matrix balls, and constrained Fenchel identities -/

/-- For every real positive semidefinite matrix $S \succeq 0$, its Frobenius norm is bounded above
by its trace: $\lVert S \rVert_F \le \mathrm{Tr}(S)$. -/
theorem posSemidef_frobenius_norm_le_trace {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    ‖S‖ ≤ S.trace := by
  have htr_nonneg : 0 ≤ S.trace := hS.trace_nonneg
  rw [← Real.sqrt_sq (norm_nonneg S), ← Real.sqrt_sq htr_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖S‖ ^ 2 = ∑ i : Fin d, (hS.isHermitian.eigenvalues i) ^ 2 := by
    let u := hS.isHermitian.eigenvectorUnitary
    let U : Matrix (Fin d) (Fin d) ℝ := u
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues)
    have hspec : S = U * D * star U := by
      have hs := hS.isHermitian.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hs
    have htr_sq : ‖S‖ ^ 2 = (Sᵀ * S).trace := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    have hsymm : Sᵀ = S := hS.isHermitian
    rw [htr_sq, hsymm]
    calc (S * S).trace
        = ((U * D * star U) * (U * D * star U)).trace := by rw [← hspec]
      _ = (U * (D * (star U * U) * D) * star U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (D * D) * star U).trace := by rw [Unitary.coe_star_mul_self u, Matrix.mul_one]
      _ = (star U * (U * (D * D))).trace := Matrix.trace_mul_comm _ _
      _ = ((star U * U) * (D * D)).trace := by rw [Matrix.mul_assoc]
      _ = (D * D).trace := by rw [Unitary.coe_star_mul_self u, Matrix.one_mul]
      _ = ∑ i : Fin d, (hS.isHermitian.eigenvalues i) ^ 2 := by
          simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace, sq]
  have htr_eig : S.trace = ∑ i : Fin d, hS.isHermitian.eigenvalues i :=
    hS.isHermitian.trace_eq_sum_eigenvalues
  rw [h1, htr_eig]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hS.eigenvalues_nonneg i

/-- Frobenius-norm bound on `mapSecondMoment`:
$\lVert S_m \rVert_F \le \mathrm{Tr}(S_m) = \int \lVert m(x) \rVert^2 \, d\mu(x)$. -/
theorem frobNorm_mapSecondMoment_le_integral {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    ‖mapSecondMoment μ m‖ ≤ ∫ x, ‖m x‖ ^ 2 ∂μ :=
  (posSemidef_frobenius_norm_le_trace (posSemidef_mapSecondMoment hm)).trans_eq
    (trace_mapSecondMoment hm)

private lemma sq_integral_mul_le_integral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * ∫ x, (g x) ^ 2 ∂μ := by
  set A : ℝ := ∫ x, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x, f x * g x ∂μ
  set C : ℝ := ∫ x, (g x) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hint1 : Integrable (fun x ↦ (f x) ^ 2 - 2 * t * (f x * g x)) μ :=
      hf2.sub (hfg.const_mul (2 * t))
    have hint2 : Integrable (fun x ↦ t ^ 2 * (g x) ^ 2) μ := hg2.const_mul (t ^ 2)
    have hrew : (fun x ↦ (f x - t * g x) ^ 2) =
        fun x ↦ ((f x) ^ 2 - 2 * t * (f x * g x)) + t ^ 2 * (g x) ^ 2 := by
      ext x; ring
    have hnonneg : 0 ≤ ∫ x, (f x - t * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hrew, integral_add hint1 hint2, integral_sub hf2 (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    linarith
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hC_nn.eq_or_lt with hC0 | hC_pos
  · rw [← hC0, mul_zero]
    by_contra hB_pos
    have hB_ne : B ≠ 0 := fun h0 ↦ hB_pos (by simp [h0])
    have ht := hquad ((A + 1) / (2 * B))
    have hcancel : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
      field_simp [hB_ne]
    rw [← hC0, mul_zero, add_zero, hcancel] at ht
    linarith
  · have ht := hquad (B / C)
    have hmul : 0 ≤ C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) :=
      mul_nonneg hC_pos.le ht
    have hsimp : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by
      field_simp [hC_pos.ne']
      ring
    linarith

/-- Cauchy–Schwarz Frobenius bound on `mapCrossMoment`:
$\lVert M_m \rVert_F \le \sqrt{M_2(\mu) \int \lVert m(x) \rVert^2 \, d\mu(x)}$. -/
theorem frobNorm_mapCrossMoment_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ) :
    ‖mapCrossMoment μ m‖ ≤ Real.sqrt (secondMoment μ * ∫ x, ‖m x‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  have hcs : ∀ i : Fin dx, ∀ j : Fin dy,
      (mapCrossMoment μ m i j) ^ 2 ≤ (∫ x, (x i) ^ 2 ∂μ) * ∫ x, (m x j) ^ 2 ∂μ := fun i j ↦ by
    rw [mapCrossMoment_apply]
    exact sq_integral_mul_le_integral_sq_mul
      (by simpa [sq] using integrable_coord_mul_of_memLp_two hμ hμ i i)
      (by simpa [sq] using integrable_coord_mul_of_memLp_two hm hm j j)
      (integrable_coord_mul_of_memLp_two hμ hm i j)
  calc ∑ i : Fin dx, ∑ j : Fin dy, (mapCrossMoment μ m i j) ^ 2
      ≤ ∑ i : Fin dx, ∑ j : Fin dy, (∫ x, (x i) ^ 2 ∂μ) * ∫ x, (m x j) ^ 2 ∂μ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = (∑ i : Fin dx, ∫ x, (x i) ^ 2 ∂μ) * ∑ j : Fin dy, ∫ x, (m x j) ^ 2 ∂μ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = secondMoment μ * ∫ x, ‖m x‖ ^ 2 ∂μ := by
        have hx : (∑ i : Fin dx, ∫ x, (x i) ^ 2 ∂μ) = secondMoment μ := by
          have ht := trace_secondMomentMatrix hμ
          simp only [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply, ← sq] at ht
          exact ht
        have hm' : (∑ j : Fin dy, ∫ x, (m x j) ^ 2 ∂μ) = ∫ x, ‖m x‖ ^ 2 ∂μ := by
          have ht := trace_mapSecondMoment hm
          simp only [Matrix.trace, Matrix.diag_apply, mapSecondMoment_apply, ← sq] at ht
          exact ht
        rw [hx, hm']

/-- Cauchy–Schwarz Frobenius bound on `couplingCrossMoment` for any $\pi \in \Pi(\mu, \nu)$:
$\lVert M_\pi \rVert_F \le \sqrt{M_2(\mu) M_2(\nu)}$. -/
theorem frobNorm_couplingCrossMoment_le {dx dy : ℕ} {μ : Measure (Eucl dx)}
    {ν : Measure (Eucl dy)} (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ)
    (hν : MemLp (id : Eucl dy → Eucl dy) 2 ν) {π : Measure (Eucl dx × Eucl dy)}
    (hπ : TauCeti.IsCoupling π μ ν) :
    ‖couplingCrossMoment π‖ ≤ Real.sqrt (secondMoment μ * secondMoment ν) := by
  have h1 : MemLp (Prod.fst : Eucl dx × Eucl dy → Eucl dx) 2 π :=
    (hπ.measurePreserving_fst.map_eq.symm ▸ hμ).comp_of_map measurable_fst.aemeasurable
  have h2 : MemLp (Prod.snd : Eucl dx × Eucl dy → Eucl dy) 2 π :=
    (hπ.measurePreserving_snd.map_eq.symm ▸ hν).comp_of_map measurable_snd.aemeasurable
  rw [← Real.sqrt_sq (norm_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  have hcs : ∀ i : Fin dx, ∀ j : Fin dy,
      (couplingCrossMoment π i j) ^ 2 ≤ (∫ q, (q.1 i) ^ 2 ∂π) * ∫ q, (q.2 j) ^ 2 ∂π := fun i j ↦ by
    rw [couplingCrossMoment_apply]
    exact sq_integral_mul_le_integral_sq_mul
      (by simpa [sq] using integrable_coord_mul_of_memLp_two h1 h1 i i)
      (by simpa [sq] using integrable_coord_mul_of_memLp_two h2 h2 j j)
      (integrable_coord_mul_of_memLp_two h1 h2 i j)
  calc ∑ i : Fin dx, ∑ j : Fin dy, (couplingCrossMoment π i j) ^ 2
      ≤ ∑ i : Fin dx, ∑ j : Fin dy, (∫ q, (q.1 i) ^ 2 ∂π) * ∫ q, (q.2 j) ^ 2 ∂π :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = (∑ i : Fin dx, ∫ q, (q.1 i) ^ 2 ∂π) * ∑ j : Fin dy, ∫ q, (q.2 j) ^ 2 ∂π := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = secondMoment μ * secondMoment ν := by
        have hx : (∑ i : Fin dx, ∫ q, (q.1 i) ^ 2 ∂π) = secondMoment μ := by
          rw [← integral_finsetSum _ fun i _ ↦ by
            simpa [sq] using integrable_coord_mul_of_memLp_two h1 h1 i i]
          have heq : (∫ q, ∑ i : Fin dx, (q.1 i) ^ 2 ∂π) = ∫ q, ‖q.1‖ ^ 2 ∂π :=
            integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (eucl_norm_sq_eq_sum q.1).symm)
          rw [heq, hπ.integral_comp_fst (f := fun z : Eucl dx ↦ ‖z‖ ^ 2) (by fun_prop),
            secondMoment_def]
        have hy : (∑ j : Fin dy, ∫ q, (q.2 j) ^ 2 ∂π) = secondMoment ν := by
          rw [← integral_finsetSum _ fun j _ ↦ by
            simpa [sq] using integrable_coord_mul_of_memLp_two h2 h2 j j]
          have heq : (∫ q, ∑ j : Fin dy, (q.2 j) ^ 2 ∂π) = ∫ q, ‖q.2‖ ^ 2 ∂π :=
            integral_congr_ae (Filter.Eventually.of_forall fun q ↦ (eucl_norm_sq_eq_sum q.2).symm)
          rw [heq, hπ.integral_comp_snd (f := fun z : Eucl dy ↦ ‖z‖ ^ 2) (by fun_prop),
            secondMoment_def]
        rw [hx, hy]

/-- Nonemptiness of the outer Frobenius ball $\mathcal{A}_2(\mu, \nu)$ ($0 \in \mathcal{A}_2$). -/
lemma zero_mem_outerBallA {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    (0 : Matrix (Fin dx) (Fin dy) ℝ) ∈ outerBallA μ ν := by
  simp [mem_outerBallA_iff, Real.sqrt_nonneg]

/-- Convexity of the outer Frobenius ball $\mathcal{A}_2(\mu, \nu)$. -/
theorem convex_outerBallA {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    Convex ℝ (outerBallA μ ν) := by
  have hball : outerBallA μ ν =
      Metric.closedBall (0 : Matrix (Fin dx) (Fin dy) ℝ)
        (Real.sqrt (secondMoment μ * secondMoment ν)) := by
    ext A; simp [mem_outerBallA_iff, dist_zero_right]
  rw [hball]
  exact convex_closedBall _ _

/-- Compactness of the outer Frobenius ball $\mathcal{A}_2(\mu, \nu)$. -/
theorem isCompact_outerBallA {dx dy : ℕ} (μ : Measure (Eucl dx)) (ν : Measure (Eucl dy)) :
    IsCompact (outerBallA μ ν) := by
  have hball : outerBallA μ ν =
      Metric.closedBall (0 : Matrix (Fin dx) (Fin dy) ℝ)
        (Real.sqrt (secondMoment μ * secondMoment ν)) := by
    ext A; simp [mem_outerBallA_iff, dist_zero_right]
  rw [hball]
  exact isCompact_closedBall _ _

/-- Nonemptiness of the outer PSD Frobenius ball $\mathcal{B}_2(\nu)$ ($0 \in \mathcal{B}_2$). -/
lemma zero_mem_outerBallB {dy : ℕ} (ν : Measure (Eucl dy)) :
    (0 : Matrix (Fin dy) (Fin dy) ℝ) ∈ outerBallB ν := by
  simp [mem_outerBallB_iff, Matrix.PosSemidef.zero, secondMoment_nonneg]

/-- Convexity of the outer PSD Frobenius ball $\mathcal{B}_2(\nu)$. -/
theorem convex_outerBallB {dy : ℕ} (ν : Measure (Eucl dy)) :
    Convex ℝ (outerBallB ν) := by
  intro B₁ h₁ B₂ h₂ a b ha hb hab
  rw [mem_outerBallB_iff] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h₁' := Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁.1
    have h₂' := Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂.1
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      have e₁ := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) h₁'.1
      have e₂ := congrArg (fun M : Matrix (Fin dy) (Fin dy) ℝ ↦ M i j) h₂'.1
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] at e₁ e₂ ⊢
      rw [e₁, e₂]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h₁'.2 v)) (mul_nonneg hb (h₂'.2 v))
  · calc ‖a • B₁ + b • B₂‖
        ≤ ‖a • B₁‖ + ‖b • B₂‖ := norm_add_le _ _
      _ = a * ‖B₁‖ + b * ‖B₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * secondMoment ν + b * secondMoment ν :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = (a + b) * secondMoment ν := (add_mul a b _).symm
      _ = secondMoment ν := by rw [hab, one_mul]

/-- Closedness of the real positive-semidefinite cone $\mathbb{S}_+^d$. -/
theorem isClosed_posSemidef (d : ℕ) :
    IsClosed { B : Matrix (Fin d) (Fin d) ℝ | B.PosSemidef } := by
  have heq : { B : Matrix (Fin d) (Fin d) ℝ | B.PosSemidef } =
      ({ B | ∀ i j : Fin d, B j i = B i j }) ∩
        ⋂ v : Fin d → ℝ, { B | 0 ≤ v ⬝ᵥ B *ᵥ v } := by
    ext B
    simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i j
      have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) h
      simpa [Matrix.conjTranspose_apply] using hij
    · intro h
      ext i j
      simpa [Matrix.conjTranspose_apply] using h i j
  rw [heq]
  refine IsClosed.inter ?_ (isClosed_iInter fun v ↦ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
  · have hcont : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ v ⬝ᵥ B *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact isClosed_le continuous_const hcont

/-- Compactness of the outer PSD Frobenius ball $\mathcal{B}_2(\nu)$. -/
theorem isCompact_outerBallB {dy : ℕ} (ν : Measure (Eucl dy)) :
    IsCompact (outerBallB ν) := by
  have heq : outerBallB ν =
      Metric.closedBall (0 : Matrix (Fin dy) (Fin dy) ℝ) (secondMoment ν) ∩
        { B | B.PosSemidef } := by
    ext B; simp [mem_outerBallB_iff, dist_zero_right, and_comm]
  rw [heq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_posSemidef dy)

/-- Constrained Fenchel identity on $\mathcal{A}_2(\mu, \nu)$: for every
$M \in \mathcal{A}_2(\mu, \nu)$,
$\inf_{A \in \mathcal{A}_2(\mu, \nu)} (2 \lVert A \rVert_F^2 - 4 \langle A, M \rangle_F) =
-2 \lVert M \rVert_F^2$, attained uniquely at $A = M$. -/
theorem fenchel_outerBallA {dx dy : ℕ} {μ : Measure (Eucl dx)} {ν : Measure (Eucl dy)}
    {M : Matrix (Fin dx) (Fin dy) ℝ} (hM : M ∈ outerBallA μ ν) :
    sInf ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫) '' outerBallA μ ν) = -2 * ‖M‖ ^ 2 ∧
      ∀ A, (2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫ = -2 * ‖M‖ ^ 2 ↔ A = M) := by
  have hsq : ∀ A, 2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫ = 2 * ‖A - M‖ ^ 2 - 2 * ‖M‖ ^ 2 :=
    fun A ↦ two_mul_norm_sq_sub_four_inner A M
  have hge : ∀ A, -2 * ‖M‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫ := fun A ↦ by
    rw [hsq A]; nlinarith [sq_nonneg ‖A - M‖]
  have hat : 2 * ‖M‖ ^ 2 - 4 * ⟪M, M⟫ = -2 * ‖M‖ ^ 2 := by
    rw [hsq M]; simp
  refine ⟨le_antisymm ?_ ?_, fun A ↦ ?_⟩
  · have hbdd : BddBelow ((fun A ↦ 2 * ‖A‖ ^ 2 - 4 * ⟪A, M⟫) '' outerBallA μ ν) :=
      ⟨-2 * ‖M‖ ^ 2, by rintro _ ⟨A, _, rfl⟩; exact hge A⟩
    exact (csInf_le hbdd ⟨M, hM, rfl⟩).trans_eq hat
  · refine le_csInf ⟨_, M, hM, rfl⟩ ?_
    rintro _ ⟨A, _, rfl⟩
    exact hge A
  · rw [hsq A]
    constructor
    · intro h
      have h0 : ‖A - M‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · rintro rfl; simp

/-- Constrained Fenchel identity on $\mathcal{B}_2(\nu)$: for every $S \in \mathcal{B}_2(\nu)$,
$\sup_{B \in \mathcal{B}_2(\nu)} (2 \langle B, S \rangle_F - \lVert B \rVert_F^2) =
\lVert S \rVert_F^2$, attained uniquely at $B = S$. -/
theorem fenchel_outerBallB {dy : ℕ} {ν : Measure (Eucl dy)}
    {S : Matrix (Fin dy) (Fin dy) ℝ} (hS : S ∈ outerBallB ν) :
    sSup ((fun B ↦ 2 * ⟪B, S⟫ - ‖B‖ ^ 2) '' outerBallB ν) = ‖S‖ ^ 2 ∧
      ∀ B, (2 * ⟪B, S⟫ - ‖B‖ ^ 2 = ‖S‖ ^ 2 ↔ B = S) := by
  have hsq : ∀ B, 2 * ⟪B, S⟫ - ‖B‖ ^ 2 = ‖S‖ ^ 2 - ‖B - S‖ ^ 2 :=
    fun B ↦ two_mul_inner_sub_norm_sq B S
  have hle : ∀ B, 2 * ⟪B, S⟫ - ‖B‖ ^ 2 ≤ ‖S‖ ^ 2 := fun B ↦ by
    rw [hsq B]; nlinarith [sq_nonneg ‖B - S‖]
  have hat : 2 * ⟪S, S⟫ - ‖S‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [hsq S]; simp
  refine ⟨le_antisymm ?_ ?_, fun B ↦ ?_⟩
  · refine csSup_le ⟨_, S, hS, rfl⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    exact hle B
  · have hbdd : BddAbove ((fun B ↦ 2 * ⟪B, S⟫ - ‖B‖ ^ 2) '' outerBallB ν) :=
      ⟨‖S‖ ^ 2, by rintro _ ⟨B, _, rfl⟩; exact hle B⟩
    exact hat.symm.trans_le (le_csSup hbdd ⟨S, hS, rfl⟩)
  · rw [hsq B]
    constructor
    · intro h
      have h0 : ‖B - S‖ ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    · rintro rfl; simp

/-- Integral identity relating `unregCost A B` to Frobenius inner products with `mapCrossMoment`
and `mapSecondMoment`:
$\int c_{A, B}^0(x, m(x)) \, d\mu(x) = -4 \langle A, M_m \rangle_F + 2 \langle B, S_m \rangle_F$. -/
theorem integral_unregCost_eq_inner_moments {dx dy : ℕ} {μ : Measure (Eucl dx)}
    (hμ : MemLp (id : Eucl dx → Eucl dx) 2 μ) {m : Eucl dx → Eucl dy} (hm : MemLp m 2 μ)
    (A : Matrix (Fin dx) (Fin dy) ℝ) (B : Matrix (Fin dy) (Fin dy) ℝ) :
    ∫ x, unregCost A B x (m x) ∂μ =
      -4 * ⟪A, mapCrossMoment μ m⟫ + 2 * ⟪B, mapSecondMoment μ m⟫ := by
  have hx_mem : MemLp (fun x : Eucl dx ↦ x) 2 μ := hμ
  have hB_pt : ∀ x : Eucl dx, ⟪m x, B.toEuclideanLin (m x)⟫ =
      ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) := fun x ↦ by
    rw [eucl_inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hA_pt : ∀ x : Eucl dx, ⟪m x, Aᵀ.toEuclideanLin x⟫ =
      ∑ i : Fin dx, ∑ j : Fin dy, A i j * (x i * m x j) := fun x ↦ by
    rw [eucl_inner_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_B_term : ∀ j k : Fin dy, Integrable (fun x ↦ B j k * (m x j * m x k)) μ :=
    fun j k ↦ (integrable_coord_mul_of_memLp_two hm hm j k).const_mul (B j k)
  have hint_A_term : ∀ i : Fin dx, ∀ j : Fin dy, Integrable (fun x ↦ A i j * (x i * m x j)) μ :=
    fun i j ↦ (integrable_coord_mul_of_memLp_two hx_mem hm i j).const_mul (A i j)
  have hint1 : Integrable (fun x ↦ 2 * ⟪m x, B.toEuclideanLin (m x)⟫) μ := by
    have hrew : (fun x ↦ 2 * ⟪m x, B.toEuclideanLin (m x)⟫) =
        fun x ↦ 2 * ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) := by
      ext x; rw [hB_pt x]
    rw [hrew]
    exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      hint_B_term j k).const_mul 2
  have hint2 : Integrable (fun x ↦ 4 * ⟪m x, Aᵀ.toEuclideanLin x⟫) μ := by
    have hrew : (fun x ↦ 4 * ⟪m x, Aᵀ.toEuclideanLin x⟫) =
        fun x ↦ 4 * ∑ i : Fin dx, ∑ j : Fin dy, A i j * (x i * m x j) := by
      ext x; rw [hA_pt x]
    rw [hrew]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      hint_A_term i j).const_mul 4
  have hsub : (∫ x, unregCost A B x (m x) ∂μ) =
      (∫ x, 2 * ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) -
        ∫ x, 4 * ⟪m x, Aᵀ.toEuclideanLin x⟫ ∂μ := by
    simpa only [unregCost_def] using integral_sub hint1 hint2
  rw [hsub, integral_const_mul, integral_const_mul]
  have hB_int : (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) = ⟪B, mapSecondMoment μ m⟫ := by
    have h1 : (∫ x, ⟪m x, B.toEuclideanLin (m x)⟫ ∂μ) =
        ∫ x, ∑ j : Fin dy, ∑ k : Fin dy, B j k * (m x j * m x k) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hB_pt)
    rw [h1, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_B_term j k,
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_B_term j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, mapSecondMoment_apply]
  have hA_int : (∫ x, ⟪m x, Aᵀ.toEuclideanLin x⟫ ∂μ) = ⟪A, mapCrossMoment μ m⟫ := by
    have h1 : (∫ x, ⟪m x, Aᵀ.toEuclideanLin x⟫ ∂μ) =
        ∫ x, ∑ i : Fin dx, ∑ j : Fin dy, A i j * (x i * m x j) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hA_pt)
    rw [h1, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_A_term i j,
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_A_term i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, mapCrossMoment_apply]
  rw [hB_int, hA_int]
  ring

/-! ### Appendix F: Reference theorems (Strassen, Danskin, and Sion) -/

/-- Strassen's three-way martingale characterization on $\mathbb{R}^d$: for probability measures
$\eta, \nu \in \mathcal{P}_1(\mathbb{R}^d)$, the following are equivalent:
(i) convex order $\eta \preceq_{\mathrm{cx}} \nu$ (both over Lipschitz convex functions and over
all integrable convex functions),
(ii) existence of a martingale coupling $\kappa \in \Pi(\eta, \nu)$ with
$\mathbb{E}_\kappa[Y \mid Z] = Z$ almost surely, and
(iii) existence of a centered Markov dilation kernel $z \mapsto \kappa_z$ pushing $\eta$ to $\nu$
with $\int y \, d\kappa_z(y) = z$ for $\eta$-almost every $z$.
Moreover, convex order implies equality of barycenters $b(\eta) = b(\nu)$. -/
theorem strassen_characterization {d : ℕ} {η ν : Measure (Eucl d)}
    (hη : HasFiniteFirstMoment η) (hν : HasFiniteFirstMoment ν) :
    (ConvexOrder η ν ↔
      ∀ (K : ℝ≥0) (u : Eucl d → ℝ), ConvexOn ℝ Set.univ u → LipschitzWith K u →
        ∫ z, u z ∂η ≤ ∫ y, u y ∂ν) ∧
    (ConvexOrder η ν ↔ IsConvexOrderLe η ν) ∧
    (ConvexOrder η ν ↔ ∃ κ : Measure (Eucl d × Eucl d), IsMartingaleCouplingMeasure κ η ν) ∧
    (ConvexOrder η ν ↔ ∃ k : Kernel (Eucl d) (Eucl d), IsCenteredMarkovDilation η k ν) ∧
    (ConvexOrder η ν → measureBarycenter η = measureBarycenter ν) := by
  have : IsProbabilityMeasure η := hη.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_, fun hcx ↦ ?_⟩
  · rw [convexOrder_iff_forall_lipschitz]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hη, hν, h⟩⟩
  · rw [convexOrder_iff_isConvexOrderLe]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩
  · exact exists_isMartingaleCouplingMeasure_iff_convexOrder.symm
  · rw [← exists_isMartingaleCouplingMeasure_iff_convexOrder]
    constructor
    · rintro ⟨κ, hκ⟩
      let _ : IsFiniteMeasure κ := hκ.isFiniteMeasure
      have hcomp : κ.condKernel ∘ₘ η = ν := hκ.isCoupling.condKernel_comp
      have hae_int : ∀ᵐ z ∂η, Integrable (id : Eucl d → Eucl d) (κ.condKernel z) :=
        Measure.ae_integrable_of_integrable_comp (hcomp.symm ▸ hν.integrable_id)
      have hae_mean : ∀ᵐ z ∂η, ∫ y, y ∂(κ.condKernel z) = z :=
        hκ.ae_integral_condKernel_eq
      refine ⟨κ.condKernel, ⟨inferInstance, inferInstance, hcomp, ?_⟩⟩
      filter_upwards [hae_int, hae_mean] with z hz₁ hz₂ using ⟨hz₁, hz₂⟩
    · rintro ⟨k, hk⟩
      let _ : IsMarkovKernel k := hk.isMarkovKernel
      have hcomp_int : Integrable (id : Eucl d → Eucl d) (k ∘ₘ η) :=
        hk.comp_eq.symm ▸ hν.integrable_id
      exact ⟨η ⊗ₘ k, hk.comp_eq ▸ isMartingaleCouplingMeasure_compProd_of_ae
        hη.integrable_id k (hk.ae_barycenter.mono fun _ hz ↦ hz.2) hcomp_int⟩
  · rw [measureBarycenter_def, measureBarycenter_def]
    exact hcx.integral_id_eq

private lemma hasGradientAt_neg_of_hasGradientAt {q : ℕ} {f : Eucl q → ℝ} {g θ : Eucl q}
    (h : HasGradientAt f g θ) : HasGradientAt (fun θ' ↦ -f θ') (-g) θ := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL, map_neg]
  exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp h).neg

private lemma mvt_segment_gradient {q : ℕ} {X : Type*} {Θ : Set (Eucl q)}
    {Φ : Eucl q → X → ℝ} {g : Eucl q → X → Eucl q} {θ₀ d : Eucl q} (x : X)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ₀ + s • d ∈ Θ)
    (hGrad : ∀ θ ∈ Θ, ∀ y : X, HasGradientAt (fun θ' ↦ Φ θ' y) (g θ y) θ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1,
      Φ (θ₀ + d) x - Φ θ₀ x = ⟪g (θ₀ + s • d) x, d⟫ := by
  let ψ : ℝ → ℝ := fun s ↦ Φ (θ₀ + s • d) x
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ ⟪g (θ₀ + s • d) x, d⟫ s := by
    intro s hs
    have h1 : HasFDerivAt (fun θ' ↦ Φ θ' x)
        (InnerProductSpace.toDual ℝ (Eucl q) (g (θ₀ + s • d) x)) (θ₀ + s • d) :=
      hasGradientAt_iff_hasFDerivAt.mp (hGrad _ (hseg s hs) x)
    have h2 : HasDerivAt (fun t : ℝ ↦ θ₀ + t • d) d s := by
      simpa using ((hasDerivAt_id s).smul_const d).const_add θ₀
    have hc := h1.comp_hasDerivAt s h2
    simpa [ψ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have hcont : ContinuousOn ψ (Set.Icc 0 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope ψ
    (fun s ↦ ⟪g (θ₀ + s • d) x, d⟫) zero_lt_one hcont
    (fun s hs ↦ hderiv s (Set.Ioo_subset_Icc_self hs))
  refine ⟨s, hs, ?_⟩
  have hdiff : ψ 1 - ψ 0 = Φ (θ₀ + d) x - Φ θ₀ x := by simp [ψ]
  linarith [hslope]

/-- Danskin's envelope theorem for maximization: on an open domain $\Theta \subset \mathbb{R}^q$
and a metric space $X$, under local attainment, sequential optimizer stability, and joint gradient
continuity along active optimizer sequences, the directional derivative of
$V(\theta) = \sup_{x \in X} \Phi(\theta, x)$ at $\theta_0$ in direction $h$ equals
$\max_{x \in X^\star(\theta_0)} \langle g(\theta_0, x), h \rangle$. -/
theorem danskin_dirDeriv_max {q : ℕ} {X : Type*} [MetricSpace X]
    {Θ : Set (Eucl q)} (hΘ : IsOpen Θ) {Φ : Eucl q → X → ℝ} {g : Eucl q → X → Eucl q}
    {V : Eucl q → ℝ} {θ₀ : Eucl q} (hθ₀ : θ₀ ∈ Θ)
    (hGrad : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ Φ θ' x) (g θ x) θ)
    (hV_att : ∀ᶠ θ in 𝓝 θ₀, ∃ x : X, IsMaxOn (Φ θ) Set.univ x ∧ V θ = Φ θ x)
    (hAct_ne : ∃ x : X, IsMaxOn (Φ θ₀) Set.univ x ∧ V θ₀ = Φ θ₀ x)
    (hStab : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMaxOn (Φ (θseq n)) Set.univ (xseq n) ∧ V (θseq n) = Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMaxOn (Φ θ₀) Set.univ xStar ∧ V θ₀ = Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (g θ₀ xStar)))
    (h : Eucl q) :
    ∃ xMax : X, IsMaxOn (Φ θ₀) Set.univ xMax ∧ V θ₀ = Φ θ₀ xMax ∧
      (∀ x : X, IsMaxOn (Φ θ₀) Set.univ x → ⟪g θ₀ x, h⟫ ≤ ⟪g θ₀ xMax, h⟫) ∧
      Tendsto (fun t : ℝ ↦ (V (θ₀ + t • h) - V θ₀) / t) (𝓝[>] 0) (𝓝 ⟪g θ₀ xMax, h⟫) := by
  obtain ⟨x₀, hx₀_max, hx₀_eq⟩ := hAct_ne
  let Act : Set X := { x : X | IsMaxOn (Φ θ₀) Set.univ x ∧ V θ₀ = Φ θ₀ x }
  have hx₀_act : x₀ ∈ Act := ⟨hx₀_max, hx₀_eq⟩
  have hAct_of_max : ∀ x : X, IsMaxOn (Φ θ₀) Set.univ x → x ∈ Act := by
    intro x hx
    refine ⟨hx, ?_⟩
    rw [hx₀_eq]
    exact le_antisymm (isMaxOn_iff.mp hx x₀ (Set.mem_univ x₀))
      (isMaxOn_iff.mp hx₀_max x (Set.mem_univ x))
  have hseq_comp : IsSeqCompact ((fun x : X ↦ ⟪g θ₀ x, h⟫) '' Act) := by
    intro r hr
    choose xseq hxseq hx_eq using hr
    obtain ⟨xStar, σ, hσ, hxStar_max, hxStar_V, _, hg_lim⟩ :=
      hStab (fun _ ↦ θ₀) xseq tendsto_const_nhds hxseq
    refine ⟨⟪g θ₀ xStar, h⟫, ⟨xStar, ⟨hxStar_max, hxStar_V⟩, rfl⟩, σ, hσ, ?_⟩
    have h1 : Tendsto (fun k ↦ ⟪g θ₀ (xseq (σ k)), h⟫) atTop (𝓝 ⟪g θ₀ xStar, h⟫) :=
      (hg_lim (fun _ ↦ θ₀) tendsto_const_nhds).inner tendsto_const_nhds
    simpa only [Function.comp_def, hx_eq] using h1
  have hcomp_img : IsCompact ((fun x : X ↦ ⟪g θ₀ x, h⟫) '' Act) :=
    isCompact_iff_isSeqCompact.mpr hseq_comp
  obtain ⟨valMax, ⟨xMax, ⟨hxMax_max, hxMax_V⟩, rfl⟩, hvalMax⟩ :=
    hcomp_img.exists_isMaxOn ⟨_, x₀, hx₀_act, rfl⟩ continuousOn_id
  have hmax_dir : ∀ x : X, IsMaxOn (Φ θ₀) Set.univ x → ⟪g θ₀ x, h⟫ ≤ ⟪g θ₀ xMax, h⟫ :=
    fun x hx ↦ isMaxOn_iff.mp hvalMax _ ⟨x, hAct_of_max x hx, rfl⟩
  refine ⟨xMax, hxMax_max, hxMax_V, hmax_dir, ?_⟩
  have hray0 : Tendsto (fun t : ℝ ↦ θ₀ + t • h) (𝓝 (0 : ℝ)) (𝓝 θ₀) := by
    have hcont_ray : Continuous (fun t : ℝ ↦ θ₀ + t • h) := by fun_prop
    simpa using (hcont_ray.continuousAt (x := (0 : ℝ))).tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow_lim : Tendsto (fun t : ℝ ↦ (Φ (θ₀ + t • h) xMax - Φ θ₀ xMax) / t)
      (𝓝[>] 0) (𝓝 ⟪g θ₀ xMax, h⟫) := by
    have hf : HasFDerivAt (fun θ' ↦ Φ θ' xMax)
        (InnerProductSpace.toDual ℝ (Eucl q) (g θ₀ xMax)) (θ₀ + (0 : ℝ) • h) := by
      simpa using (hasGradientAt_iff_hasFDerivAt.mp (hGrad θ₀ hθ₀ xMax))
    have hd : HasDerivAt (fun t : ℝ ↦ θ₀ + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add θ₀
    have hc : HasDerivAt (fun t : ℝ ↦ Φ (θ₀ + t • h) xMax) ⟪g θ₀ xMax, h⟫ 0 := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf.comp_hasDerivAt (0 : ℝ) hd
    have hslope := hc.tendsto_slope_zero_right
    simpa [smul_smul, div_eq_inv_mul] using hslope
  have hlow_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ⟪g θ₀ xMax, h⟫ - ε < (V (θ₀ + t • h) - V θ₀) / t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        dist ((Φ (θ₀ + t • h) xMax - Φ θ₀ xMax) / t) ⟪g θ₀ xMax, h⟫ < ε :=
      Metric.tendsto_nhds.mp hlow_lim ε hε
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∃ x : X, IsMaxOn (Φ (θ₀ + t • h)) Set.univ x ∧ V (θ₀ + t • h) = Φ (θ₀ + t • h) x :=
      (hray0.eventually hV_att).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht₁ ⟨xt, hxt_max, hxt_V⟩ ht_pos
    have ht_pos' : 0 < t := ht_pos
    have hge : Φ (θ₀ + t • h) xMax ≤ V (θ₀ + t • h) := by
      rw [hxt_V]; exact isMaxOn_iff.mp hxt_max xMax (Set.mem_univ xMax)
    have hquot : (Φ (θ₀ + t • h) xMax - Φ θ₀ xMax) / t ≤ (V (θ₀ + t • h) - V θ₀) / t := by
      rw [hxMax_V]
      exact div_le_div_of_nonneg_right (by linarith) ht_pos'.le
    rw [Real.dist_eq] at ht₁
    linarith [(abs_lt.mp ht₁).1]
  have hupp_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (V (θ₀ + t • h) - V θ₀) / t < ⟪g θ₀ xMax, h⟫ + ε := by
    by_contra hnot
    have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ),
        ⟪g θ₀ xMax, h⟫ + ε ≤ (V (θ₀ + t • h) - V θ₀) / t := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun _ ht ↦ not_lt.mp ht
    obtain ⟨r, hr_pos, hrΘ⟩ := Metric.isOpen_iff.mp hΘ θ₀ hθ₀
    have hatt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (∃ x : X, IsMaxOn (Φ (θ₀ + t • h)) Set.univ x ∧ V (θ₀ + t • h) = Φ (θ₀ + t • h) x) ∧
        ‖t • h‖ < r ∧ 0 < t := by
      have h0 : Continuous (fun t : ℝ ↦ ‖t • h‖) := by fun_prop
      have h0_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • h‖ < r := by
        have ht0 : Tendsto (fun t : ℝ ↦ ‖t • h‖) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (h0.continuousAt (x := (0 : ℝ))).tendsto
        exact ht0.eventually (gt_mem_nhds hr_pos)
      have hnhds := (hray0.eventually hV_att).and h0_ev
      filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht_pos
      exact ⟨ht.1, ht.2, ht_pos⟩
    have hfreq' := hfreq.and_eventually hatt_ev
    obtain ⟨tseq, ht_tend, ht_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq'
    have ht_zero : Tendsto tseq atTop (𝓝 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin ht_tend
    choose xseq hxseq using fun n ↦ (ht_prop n).2.1
    have hθseq : Tendsto (fun n ↦ θ₀ + tseq n • h) atTop (𝓝 θ₀) := by
      simpa using tendsto_const_nhds.add (ht_zero.smul_const h)
    have hmvt_all : ∀ n, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        Φ (θ₀ + tseq n • h) (xseq n) - Φ θ₀ (xseq n) =
          tseq n * ⟪g (θ₀ + (s * tseq n) • h) (xseq n), h⟫ := by
      intro n
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ₀ + s • (tseq n • h) ∈ Θ := by
        intro s hs
        refine hrΘ ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1]
        calc s * ‖tseq n • h‖ ≤ 1 * ‖tseq n • h‖ :=
              mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
          _ < r := by simpa using (ht_prop n).2.2.1
      obtain ⟨s, hs, heq⟩ := mvt_segment_gradient (xseq n) hseg hGrad
      refine ⟨s, hs, ?_⟩
      rw [smul_smul] at heq
      rw [heq, real_inner_smul_right, mul_comm]
    choose sseq hsseq hmvt_eq using hmvt_all
    let ϑseq : ℕ → Eucl q := fun n ↦ θ₀ + (sseq n * tseq n) • h
    have hϑ_tend : Tendsto ϑseq atTop (𝓝 θ₀) := by
      have hst : Tendsto (fun n ↦ sseq n * tseq n) atTop (𝓝 0) :=
        bdd_le_mul_tendsto_zero (b := 0) (B := 1)
          (Filter.Eventually.of_forall fun n ↦ (hsseq n).1.le)
          (Filter.Eventually.of_forall fun n ↦ (hsseq n).2.le) ht_zero
      simpa [ϑseq] using tendsto_const_nhds.add (hst.smul_const h)
    obtain ⟨xStar, σ, _, hxStar_max, _, _, hg_lim⟩ := hStab _ xseq hθseq hxseq
    have hinner_lim : Tendsto (fun k ↦ ⟪g (ϑseq (σ k)) (xseq (σ k)), h⟫)
        atTop (𝓝 ⟪g θ₀ xStar, h⟫) :=
      (hg_lim ϑseq hϑ_tend).inner tendsto_const_nhds
    have hle_all : ∀ k, ⟪g θ₀ xMax, h⟫ + ε ≤ ⟪g (ϑseq (σ k)) (xseq (σ k)), h⟫ := by
      intro k
      have hk := ht_prop (σ k)
      have ht_pos : 0 < tseq (σ k) := hk.2.2.2
      have hV0 : Φ θ₀ (xseq (σ k)) ≤ V θ₀ := by
        rw [hxMax_V]; exact hxMax_max (Set.mem_univ _)
      have hnum : V (θ₀ + tseq (σ k) • h) - V θ₀ ≤
          Φ (θ₀ + tseq (σ k) • h) (xseq (σ k)) - Φ θ₀ (xseq (σ k)) := by
        rw [(hxseq (σ k)).2]; linarith
      calc ⟪g θ₀ xMax, h⟫ + ε
          ≤ (V (θ₀ + tseq (σ k) • h) - V θ₀) / tseq (σ k) := hk.1
        _ ≤ (Φ (θ₀ + tseq (σ k) • h) (xseq (σ k)) - Φ θ₀ (xseq (σ k))) / tseq (σ k) :=
            div_le_div_of_nonneg_right hnum ht_pos.le
        _ = ⟪g (ϑseq (σ k)) (xseq (σ k)), h⟫ := by
            rw [hmvt_eq (σ k), mul_div_cancel_left₀ _ ht_pos.ne']
    have hlim_ge : ⟪g θ₀ xMax, h⟫ + ε ≤ ⟪g θ₀ xStar, h⟫ :=
      ge_of_tendsto hinner_lim (Filter.Eventually.of_forall hle_all)
    linarith [hmax_dir xStar hxStar_max]
  filter_upwards [hlow_ev, hupp_ev] with t ht₁ ht₂
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Danskin's envelope theorem for minimization: on an open domain $\Theta \subset \mathbb{R}^q$
and a metric space $X$, under local attainment, sequential optimizer stability, and joint gradient
continuity along active optimizer sequences, the directional derivative of
$V(\theta) = \inf_{x \in X} \Phi(\theta, x)$ at $\theta_0$ in direction $h$ equals
$\min_{x \in X^\star(\theta_0)} \langle g(\theta_0, x), h \rangle$. -/
theorem danskin_dirDeriv_min {q : ℕ} {X : Type*} [MetricSpace X]
    {Θ : Set (Eucl q)} (hΘ : IsOpen Θ) {Φ : Eucl q → X → ℝ} {g : Eucl q → X → Eucl q}
    {V : Eucl q → ℝ} {θ₀ : Eucl q} (hθ₀ : θ₀ ∈ Θ)
    (hGrad : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ Φ θ' x) (g θ x) θ)
    (hV_att : ∀ᶠ θ in 𝓝 θ₀, ∃ x : X, IsMinOn (Φ θ) Set.univ x ∧ V θ = Φ θ x)
    (hAct_ne : ∃ x : X, IsMinOn (Φ θ₀) Set.univ x ∧ V θ₀ = Φ θ₀ x)
    (hStab : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMinOn (Φ (θseq n)) Set.univ (xseq n) ∧ V (θseq n) = Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMinOn (Φ θ₀) Set.univ xStar ∧ V θ₀ = Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (g θ₀ xStar)))
    (h : Eucl q) :
    ∃ xMin : X, IsMinOn (Φ θ₀) Set.univ xMin ∧ V θ₀ = Φ θ₀ xMin ∧
      (∀ x : X, IsMinOn (Φ θ₀) Set.univ x → ⟪g θ₀ xMin, h⟫ ≤ ⟪g θ₀ x, h⟫) ∧
      Tendsto (fun t : ℝ ↦ (V (θ₀ + t • h) - V θ₀) / t) (𝓝[>] 0) (𝓝 ⟪g θ₀ xMin, h⟫) := by
  have hGrad_neg : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ -Φ θ' x) (-g θ x) θ :=
    fun θ hθ x ↦ hasGradientAt_neg_of_hasGradientAt (hGrad θ hθ x)
  have hV_att_neg : ∀ᶠ θ in 𝓝 θ₀,
      ∃ x : X, IsMaxOn (fun x ↦ -Φ θ x) Set.univ x ∧ (-V θ) = -Φ θ x := by
    filter_upwards [hV_att] with θ ⟨x, hx_min, hx_V⟩
    exact ⟨x, hx_min.neg, neg_inj.mpr hx_V⟩
  obtain ⟨x₀, hx₀_min, hx₀_V⟩ := hAct_ne
  have hAct_neg : ∃ x : X, IsMaxOn (fun x ↦ -Φ θ₀ x) Set.univ x ∧ (-V θ₀) = -Φ θ₀ x :=
    ⟨x₀, hx₀_min.neg, neg_inj.mpr hx₀_V⟩
  have hStab_neg : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMaxOn (fun x ↦ -Φ (θseq n) x) Set.univ (xseq n) ∧
        (-V (θseq n)) = -Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMaxOn (fun x ↦ -Φ θ₀ x) Set.univ xStar ∧ (-V θ₀) = -Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ -g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (-g θ₀ xStar)) := by
    intro θseq xseq hθ hmax
    have hmin_seq : ∀ n, IsMinOn (Φ (θseq n)) Set.univ (xseq n) ∧
        V (θseq n) = Φ (θseq n) (xseq n) := fun n ↦
      ⟨by simpa using (hmax n).1.neg, neg_inj.mp (hmax n).2⟩
    obtain ⟨xStar, σ, hσ, hx_min, hx_V, hx_tend, hg_tend⟩ := hStab θseq xseq hθ hmin_seq
    exact ⟨xStar, σ, hσ, hx_min.neg, neg_inj.mpr hx_V, hx_tend,
      fun ϑseq hϑ ↦ (hg_tend ϑseq hϑ).neg⟩
  obtain ⟨xMin, hx_max, hx_V, hdir, htend⟩ :=
    danskin_dirDeriv_max hΘ hθ₀ hGrad_neg hV_att_neg hAct_neg hStab_neg h
  refine ⟨xMin, by simpa using hx_max.neg, neg_inj.mp hx_V, fun x hx ↦ ?_, ?_⟩
  · have h1 := hdir x hx.neg
    simp only [inner_neg_left] at h1
    linarith
  · have htend_neg := htend.neg
    simp only [inner_neg_left, neg_neg] at htend_neg
    refine htend_neg.congr fun t ↦ ?_
    ring

/-- Fréchet differentiability in Danskin's maximization envelope theorem when all active optimizers
at $\theta_0$ share a common outer gradient $p$: $\nabla V(\theta_0) = p$. -/
theorem danskin_hasGradientAt_max {q : ℕ} {X : Type*} [MetricSpace X]
    {Θ : Set (Eucl q)} (hΘ : IsOpen Θ) {Φ : Eucl q → X → ℝ} {g : Eucl q → X → Eucl q}
    {V : Eucl q → ℝ} {θ₀ : Eucl q} (hθ₀ : θ₀ ∈ Θ)
    (hGrad : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ Φ θ' x) (g θ x) θ)
    (hV_att : ∀ᶠ θ in 𝓝 θ₀, ∃ x : X, IsMaxOn (Φ θ) Set.univ x ∧ V θ = Φ θ x)
    (hAct_ne : ∃ x : X, IsMaxOn (Φ θ₀) Set.univ x ∧ V θ₀ = Φ θ₀ x)
    (hStab : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMaxOn (Φ (θseq n)) Set.univ (xseq n) ∧ V (θseq n) = Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMaxOn (Φ θ₀) Set.univ xStar ∧ V θ₀ = Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (g θ₀ xStar)))
    {p : Eucl q} (hUniqueGrad : ∀ x : X, IsMaxOn (Φ θ₀) Set.univ x → g θ₀ x = p) :
    HasGradientAt V p θ₀ := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨x₀, hx₀_max, hx₀_V⟩ := hAct_ne
  have hg₀ : g θ₀ x₀ = p := hUniqueGrad x₀ hx₀_max
  have hf₀ : HasFDerivAt (fun θ' ↦ Φ θ' x₀) (innerSL ℝ p) θ₀ := by
    rw [← hg₀]
    exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hGrad θ₀ hθ₀ x₀)
  have hlow_ev : ∀ᶠ θ in 𝓝 θ₀,
      ‖Φ θ x₀ - Φ θ₀ x₀ - innerSL ℝ p (θ - θ₀)‖ ≤ ε * ‖θ - θ₀‖ :=
    (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf₀)) hε
  have hupp_ev : ∀ᶠ θ in 𝓝 θ₀,
      V θ - V θ₀ - innerSL ℝ p (θ - θ₀) ≤ ε * ‖θ - θ₀‖ := by
    by_contra hnot
    have hfreq : ∃ᶠ θ in 𝓝 θ₀,
        ε * ‖θ - θ₀‖ < V θ - V θ₀ - innerSL ℝ p (θ - θ₀) := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun _ hθ ↦ not_le.mp hθ
    obtain ⟨r, hr_pos, hrΘ⟩ := Metric.isOpen_iff.mp hΘ θ₀ hθ₀
    have hfreq' := hfreq.and_eventually (hV_att.and (Metric.ball_mem_nhds θ₀ hr_pos))
    obtain ⟨θseq, hθ_tend, hθ_prop⟩ := Filter.exists_seq_forall_of_frequently hfreq'
    choose xseq hxseq using fun n ↦ (hθ_prop n).2.1
    have hmvt_all : ∀ n, ∃ s ∈ Set.Ioo (0 : ℝ) 1,
        Φ (θseq n) (xseq n) - Φ θ₀ (xseq n) =
          ⟪g (θ₀ + s • (θseq n - θ₀)) (xseq n), θseq n - θ₀⟫ := by
      intro n
      have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, θ₀ + s • (θseq n - θ₀) ∈ Θ := by
        intro s hs
        refine hrΘ ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1]
        have hball : ‖θseq n - θ₀‖ < r := by
          simpa [Metric.mem_ball, dist_eq_norm] using (hθ_prop n).2.2
        calc s * ‖θseq n - θ₀‖ ≤ 1 * ‖θseq n - θ₀‖ :=
              mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
          _ < r := by linarith
      obtain ⟨s, hs, heq⟩ := mvt_segment_gradient (xseq n) hseg hGrad
      refine ⟨s, hs, ?_⟩
      simpa [add_sub_cancel] using heq
    choose sseq hsseq hmvt_eq using hmvt_all
    let ϑseq : ℕ → Eucl q := fun n ↦ θ₀ + sseq n • (θseq n - θ₀)
    have hϑ_tend : Tendsto ϑseq atTop (𝓝 θ₀) := by
      have hdiff_zero : Tendsto (fun n ↦ ‖θseq n - θ₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hθ_tend
      have hsmul_zero : Tendsto (fun n ↦ sseq n • (θseq n - θ₀)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_zero
        rw [norm_smul, Real.norm_of_nonneg (hsseq n).1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hsseq n).2.le
      simpa [ϑseq] using tendsto_const_nhds.add hsmul_zero
    obtain ⟨xStar, σ, _, hxStar_max, _, _, hg_lim⟩ := hStab θseq xseq hθ_tend hxseq
    have hg_p : Tendsto (fun k ↦ g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 p) := by
      rw [← hUniqueGrad xStar hxStar_max]
      exact hg_lim ϑseq hϑ_tend
    have hnorm_lt : ∀ᶠ k in atTop, ‖g (ϑseq (σ k)) (xseq (σ k)) - p‖ < ε := by
      have hn : Tendsto (fun k ↦ ‖g (ϑseq (σ k)) (xseq (σ k)) - p‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hg_p
      exact hn.eventually (gt_mem_nhds hε)
    obtain ⟨k, hk_lt⟩ := hnorm_lt.exists
    have hk_gt := (hθ_prop (σ k)).1
    have hV0 : Φ θ₀ (xseq (σ k)) ≤ V θ₀ := by
      rw [hx₀_V]; exact hx₀_max (Set.mem_univ _)
    have h1 : V (θseq (σ k)) - V θ₀ - innerSL ℝ p (θseq (σ k) - θ₀) ≤
        ⟪g (ϑseq (σ k)) (xseq (σ k)) - p, θseq (σ k) - θ₀⟫ := by
      rw [(hxseq (σ k)).2, innerSL_apply_apply, inner_sub_left]
      linarith [hmvt_eq (σ k)]
    have h2 : ⟪g (ϑseq (σ k)) (xseq (σ k)) - p, θseq (σ k) - θ₀⟫ ≤
        ‖g (ϑseq (σ k)) (xseq (σ k)) - p‖ * ‖θseq (σ k) - θ₀‖ :=
      real_inner_le_norm _ _
    have h3 : ‖g (ϑseq (σ k)) (xseq (σ k)) - p‖ * ‖θseq (σ k) - θ₀‖ ≤
        ε * ‖θseq (σ k) - θ₀‖ :=
      mul_le_mul_of_nonneg_right hk_lt.le (norm_nonneg _)
    linarith
  filter_upwards [hlow_ev, hupp_ev, hV_att] with θ hlow hupp ⟨xθ, hxθ_max, hxθ_V⟩
  have hlower : -(ε * ‖θ - θ₀‖) ≤ V θ - V θ₀ - innerSL ℝ p (θ - θ₀) := by
    have hge : Φ θ x₀ ≤ V θ := by rw [hxθ_V]; exact hxθ_max (Set.mem_univ x₀)
    rw [Real.norm_eq_abs] at hlow
    linarith [(abs_le.mp hlow).1, hx₀_V]
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hlower, hupp⟩

/-- Fréchet differentiability in Danskin's minimization envelope theorem when all active optimizers
at $\theta_0$ share a common outer gradient $p$: $\nabla V(\theta_0) = p$. -/
theorem danskin_hasGradientAt_min {q : ℕ} {X : Type*} [MetricSpace X]
    {Θ : Set (Eucl q)} (hΘ : IsOpen Θ) {Φ : Eucl q → X → ℝ} {g : Eucl q → X → Eucl q}
    {V : Eucl q → ℝ} {θ₀ : Eucl q} (hθ₀ : θ₀ ∈ Θ)
    (hGrad : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ Φ θ' x) (g θ x) θ)
    (hV_att : ∀ᶠ θ in 𝓝 θ₀, ∃ x : X, IsMinOn (Φ θ) Set.univ x ∧ V θ = Φ θ x)
    (hAct_ne : ∃ x : X, IsMinOn (Φ θ₀) Set.univ x ∧ V θ₀ = Φ θ₀ x)
    (hStab : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMinOn (Φ (θseq n)) Set.univ (xseq n) ∧ V (θseq n) = Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMinOn (Φ θ₀) Set.univ xStar ∧ V θ₀ = Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (g θ₀ xStar)))
    {p : Eucl q} (hUniqueGrad : ∀ x : X, IsMinOn (Φ θ₀) Set.univ x → g θ₀ x = p) :
    HasGradientAt V p θ₀ := by
  have hGrad_neg : ∀ θ ∈ Θ, ∀ x : X, HasGradientAt (fun θ' ↦ -Φ θ' x) (-g θ x) θ :=
    fun θ hθ x ↦ hasGradientAt_neg_of_hasGradientAt (hGrad θ hθ x)
  have hV_att_neg : ∀ᶠ θ in 𝓝 θ₀,
      ∃ x : X, IsMaxOn (fun x ↦ -Φ θ x) Set.univ x ∧ (-V θ) = -Φ θ x := by
    filter_upwards [hV_att] with θ ⟨x, hx_min, hx_V⟩
    exact ⟨x, hx_min.neg, neg_inj.mpr hx_V⟩
  obtain ⟨x₀, hx₀_min, hx₀_V⟩ := hAct_ne
  have hAct_neg : ∃ x : X, IsMaxOn (fun x ↦ -Φ θ₀ x) Set.univ x ∧ (-V θ₀) = -Φ θ₀ x :=
    ⟨x₀, hx₀_min.neg, neg_inj.mpr hx₀_V⟩
  have hStab_neg : ∀ (θseq : ℕ → Eucl q) (xseq : ℕ → X),
      Tendsto θseq atTop (𝓝 θ₀) →
      (∀ n, IsMaxOn (fun x ↦ -Φ (θseq n) x) Set.univ (xseq n) ∧
        (-V (θseq n)) = -Φ (θseq n) (xseq n)) →
      ∃ (xStar : X) (σ : ℕ → ℕ), StrictMono σ ∧
        IsMaxOn (fun x ↦ -Φ θ₀ x) Set.univ xStar ∧ (-V θ₀) = -Φ θ₀ xStar ∧
        Tendsto (xseq ∘ σ) atTop (𝓝 xStar) ∧
        ∀ (ϑseq : ℕ → Eucl q), Tendsto ϑseq atTop (𝓝 θ₀) →
          Tendsto (fun k ↦ -g (ϑseq (σ k)) (xseq (σ k))) atTop (𝓝 (-g θ₀ xStar)) := by
    intro θseq xseq hθ hmax
    have hmin_seq : ∀ n, IsMinOn (Φ (θseq n)) Set.univ (xseq n) ∧
        V (θseq n) = Φ (θseq n) (xseq n) := fun n ↦
      ⟨by simpa using (hmax n).1.neg, neg_inj.mp (hmax n).2⟩
    obtain ⟨xStar, σ, hσ, hx_min, hx_V, hx_tend, hg_tend⟩ := hStab θseq xseq hθ hmin_seq
    exact ⟨xStar, σ, hσ, hx_min.neg, neg_inj.mpr hx_V, hx_tend,
      fun ϑseq hϑ ↦ (hg_tend ϑseq hϑ).neg⟩
  have hneg := danskin_hasGradientAt_max (V := fun θ ↦ -V θ) hΘ hθ₀ hGrad_neg
    hV_att_neg hAct_neg hStab_neg (p := -p)
    (fun x hx ↦ neg_inj.mpr (hUniqueGrad x (by simpa using hx.neg)))
  have hpos := hasGradientAt_neg_of_hasGradientAt hneg
  simpa only [neg_neg] using hpos

/-- Sion's minimax theorem in `EReal` (compact minimizing set $X$, possibly noncompact maximizing
set $Y$): if $X \subset E$ is a nonempty compact convex set and $Y \subset F$ is a nonempty convex
set in real topological vector spaces, $x \mapsto f(x, y)$ is lower semicontinuous and quasiconvex
on $X$ for each $y \in Y$, and $y \mapsto f(x, y)$ is upper semicontinuous and quasiconcave on $Y$
for each $x \in X$, then
$\min_{x \in X} \sup_{y \in Y} f(x, y) = \sup_{y \in Y} \min_{x \in X} f(x, y)$ in `EReal` and the
outer minimum on $X$ is attained. -/
theorem sion_minimax_ereal {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y)
    (hlsc_x : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv_x : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (husc_y : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc_y : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y)) :
    (⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal)) = (⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal)) ∧
      ∃ xStar ∈ X, (⨆ y ∈ Y, (f xStar y : EReal)) = ⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal) := by
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hneg := Optimization.iSup_iInf_eq_iInf_iSup_of_quasiconvexOn_complete (β := ERealᵒᵈ)
    (X := Y) (Y := X) (L := fun y x ↦ OrderDual.toDual (f x y : EReal))
    hX_ne hX_conv hX_comp
    (fun x hx ↦ (continuous_coe_real_ereal.comp_upperSemicontinuousOn (husc_y x hx)
      EReal.coe_strictMono.monotone))
    (fun x hx ↦ ((hqconc_y x hx).monotone_comp (g := Real.toEReal)
      EReal.coe_strictMono.monotone).dual)
    (fun y hy ↦ (continuous_coe_real_ereal.comp_lowerSemicontinuousOn (hlsc_x y hy)
      EReal.coe_strictMono.monotone))
    (fun y hy ↦ (by
      have hYc : Convex ℝ Y := hY_conv
      let _ := y₀; let _ := hy₀; let _ := hYc
      exact ((hqconv_x y hy).monotone_comp (g := Real.toEReal)
        EReal.coe_strictMono.monotone).dual))
  have heq : (⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal)) = ⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal) := by
    have h := congrArg OrderDual.ofDual hneg
    simp only [ofDual_iSup, ofDual_iInf, OrderDual.ofDual_toDual] at h
    exact h
  obtain ⟨xStar, hxStar, hx_eq⟩ :=
    Optimization.exists_iSup_eq_iSup_iInf_of_quasiconvexOn_quasiconcaveOn
      hX_ne hX_conv hX_comp hlsc_x hqconv_x husc_y hqconc_y
  exact ⟨heq, xStar, hxStar, hx_eq.trans heq.symm⟩

private lemma ereal_coe_sInf_image_local {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (g '' s)) :
    ((sInf (g '' s) : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  · obtain ⟨x₀, hx₀⟩ := hs
    have htop : (⨅ x ∈ s, (g x : EReal)) ≠ ⊤ :=
      (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)).ne
    obtain ⟨b, hb⟩ := hbdd
    have hbot : (⨅ x ∈ s, (g x : EReal)) ≠ ⊥ := by
      have hge : (b : EReal) ≤ ⨅ x ∈ s, (g x : EReal) :=
        le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hb ⟨x, hx, rfl⟩)
      exact (lt_of_lt_of_le (EReal.bot_lt_coe b) hge).ne'
    have hm : (((⨅ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨅ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hm]
    refine EReal.coe_le_coe_iff.mpr (le_csInf (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hm.trans_le (iInf₂_le x hx))

private lemma ereal_coe_sSup_image_local {α : Type*} {s : Set α} {g : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (g '' s)) :
    ((sSup (g '' s) : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := hs
    have hbot : (⨆ x ∈ s, (g x : EReal)) ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le x₀ hx₀ le_rfl)).ne'
    obtain ⟨B, hB⟩ := hbdd
    have htop : (⨆ x ∈ s, (g x : EReal)) ≠ ⊤ := by
      have hle : (⨆ x ∈ s, (g x : EReal)) ≤ (B : EReal) :=
        iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (hB ⟨x, hx, rfl⟩)
      exact (lt_of_le_of_lt hle (EReal.coe_lt_top B)).ne
    have hM : (((⨆ x ∈ s, (g x : EReal)).toReal : ℝ) : EReal) = ⨆ x ∈ s, (g x : EReal) :=
      EReal.coe_toReal htop hbot
    rw [← hM]
    refine EReal.coe_le_coe_iff.mpr (csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans_eq hM.symm)
  · exact iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- Guarded real-valued Sion minimax theorem: when $X \subset E$ is nonempty, compact, and convex,
$Y \subset F$ is nonempty and convex, $f(\cdot, y)$ is lower semicontinuous and quasiconvex on $X$,
$f(x, \cdot)$ is upper semicontinuous and quasiconcave on $Y$, and each $y \mapsto f(x, y)$ is
bounded above on $Y$ for $x \in X$, the real minimax and maximin values agree and the outer minimum
on $X$ is attained. -/
theorem sion_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F]
    {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X) (hX_comp : IsCompact X)
    (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y)
    (hlsc_x : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hqconv_x : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ f x y))
    (husc_y : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ f x y) Y)
    (hqconc_y : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ f x y))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) =
        sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) ∧
      ∃ xStar ∈ X,
        sSup ((fun y ↦ f xStar y) '' Y) =
          sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ f x y) '' X) :=
    fun y hy ↦ (hlsc_x y hy).bddBelow_of_isCompact hX_comp
  have houter_bdd_below : BddBelow ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) := by
    refine ⟨sInf ((fun x ↦ f x y₀) '' X), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbdd_below y₀ hy₀) ⟨x, hx, rfl⟩).trans
      (le_csSup (hbdd_above x hx) ⟨y₀, hy₀, rfl⟩)
  have houter_bdd_above : BddAbove ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) := by
    refine ⟨sSup ((fun y ↦ f x₀ y) '' Y), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbdd_below y hy) ⟨x₀, hx₀, rfl⟩).trans
      (le_csSup (hbdd_above x₀ hx₀) ⟨y, hy, rfl⟩)
  have h1 : ((sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) : ℝ) : EReal) =
      ⨅ x ∈ X, ⨆ y ∈ Y, (f x y : EReal) := by
    rw [ereal_coe_sInf_image_local ⟨x₀, hx₀⟩ houter_bdd_below]
    exact iInf_congr fun x ↦ iInf_congr fun hx ↦
      ereal_coe_sSup_image_local ⟨y₀, hy₀⟩ (hbdd_above x hx)
  have h2 : ((sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) : ℝ) : EReal) =
      ⨆ y ∈ Y, ⨅ x ∈ X, (f x y : EReal) := by
    rw [ereal_coe_sSup_image_local ⟨y₀, hy₀⟩ houter_bdd_above]
    exact iSup_congr fun y ↦ iSup_congr fun hy ↦
      ereal_coe_sInf_image_local ⟨x₀, hx₀⟩ (hbdd_below y hy)
  obtain ⟨heq_e, xStar, hxStar, hx_eq⟩ := sion_minimax_ereal ⟨x₀, hx₀⟩ hX_conv hX_comp
    ⟨y₀, hy₀⟩ hY_conv hlsc_x hqconv_x husc_y hqconc_y
  have heq : sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) =
      sSup ((fun y ↦ sInf ((fun x ↦ f x y) '' X)) '' Y) :=
    EReal.coe_eq_coe_iff.mp (h1.trans (heq_e.trans h2.symm))
  have hxStar_real : ((sSup ((fun y ↦ f xStar y) '' Y) : ℝ) : EReal) =
      ((sInf ((fun x ↦ sSup ((fun y ↦ f x y) '' Y)) '' X) : ℝ) : EReal) := by
    rw [ereal_coe_sSup_image_local ⟨y₀, hy₀⟩ (hbdd_above xStar hxStar), h1]
    exact hx_eq
  exact ⟨heq, xStar, hxStar, EReal.coe_eq_coe_iff.mp hxStar_real⟩

end Papers.arxiv_2608_25145

end
