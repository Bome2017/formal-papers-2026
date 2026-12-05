module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "Geodesic Interpolation on
   the Grassmann Manifold: GLERP and Recursive GIDER Interpolants", arXiv:2606.16463,
   https://arxiv.org/abs/2606.16463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16463.GlerpExpansion
public import Papers.arxiv_2606_16463.SliceRegularity

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Local Coordinate Stability for Recursive $\mathrm{GIDER}_n$ Interpolants

This module formalizes Lemma 5.2 (`\label{lemma:local_stability}`) of Section 5
(`\label{sec:accuracy}`) of Shingyu Leung, *"Geodesic Interpolation on the Grassmann Manifold:
GLERP and Recursive GIDER Interpolants"* (`arXiv:2606.16463v1`).

## Main declarations

* `Papers.«arxiv-2606.16463».local_stability`: under Assumption 5.1 (`GiderNormalAssumption`),
  for any $C^{n+1}$ Grassmann curve $\gamma : [a, b] \to \mathrm{Gr}(r, m)$ and any smooth
  coordinate chart $\phi : U \to \mathbb{R}^{r(m - r)}$, the coordinate representation
  $F_h(t) = \phi(\mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t))$ belongs to
  $C^{n+1}([t_0, t_n]; \mathbb{R}^{r(m - r)})$ and satisfies a uniform derivative bound
  $\|F_h^{(n+1)}(t)\| \le C$ on $[t_0, t_n]$ for all sufficiently small $h > 0$.

## Source correspondence

* `leu26_NoFormat.tex` (`arXiv:2606.16463v1`):
  - Section 5 (`\label{sec:accuracy}`), Lemma 5.2 (`\label{lemma:local_stability}`).
-/

public section

open Bundle Matrix MeasureTheory Set TauCeti TauCeti.finiteGrassmannian TauCeti.Manifold
open scoped ContDiff Manifold Pointwise Topology RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2606_16463

/-! ### 1. Grid-Shift Identity, Triangular Parameter Domains, and Slice Derivatives -/

private lemma giderIter_shift_step {r m : ℕ} (Y : ℕ → Grassmannian r m) (tNodes : ℕ → ℝ)
    (k j : ℕ) (t : ℝ) :
    giderIter (fun i ↦ Y (i + 1)) (fun i ↦ tNodes (i + 1)) k j t =
      giderIter Y tNodes k (j + 1) t := by
  induction k generalizing j with
  | zero => simp only [giderIter_zero]
  | succ k ih =>
      rw [giderIter_succ, giderIter_succ, ih j, ih (j + 1)]
      congr 1
      rw [nevilleWeight_def]
      simp only [Nat.add_right_comm]

private def triParamDomain (a' b' : ℝ) (k : ℕ) (h_k : ℝ) : Set (ℝ × ℝ) :=
  {p | a' ≤ p.1 ∧ p.1 + (k : ℝ) * p.2 ≤ b' ∧ 0 ≤ p.2 ∧ p.2 ≤ h_k}

private lemma convex_triParamDomain (a' b' : ℝ) (k : ℕ) (h_k : ℝ) :
    Convex ℝ (triParamDomain a' b' k h_k) := by
  intro p hp q hq u v hu hv huv
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a' ≤ u * p.1 + v * q.1
    have h1 := mul_le_mul_of_nonneg_left hp.1 hu
    have h2 := mul_le_mul_of_nonneg_left hq.1 hv
    have ha : u * a' + v * a' = a' := by linear_combination a' * huv
    linarith
  · change u * p.1 + v * q.1 + (k : ℝ) * (u * p.2 + v * q.2) ≤ b'
    have hsum : u * p.1 + v * q.1 + (k : ℝ) * (u * p.2 + v * q.2) =
        u * (p.1 + (k : ℝ) * p.2) + v * (q.1 + (k : ℝ) * q.2) := by ring
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left hp.2.1 hu
    have h2 := mul_le_mul_of_nonneg_left hq.2.1 hv
    have hb : u * b' + v * b' = b' := by linear_combination b' * huv
    linarith
  · change 0 ≤ u * p.2 + v * q.2
    exact add_nonneg (mul_nonneg hu hp.2.2.1) (mul_nonneg hv hq.2.2.1)
  · change u * p.2 + v * q.2 ≤ h_k
    have h1 := mul_le_mul_of_nonneg_left hp.2.2.2 hu
    have h2 := mul_le_mul_of_nonneg_left hq.2.2.2 hv
    have hh : u * h_k + v * h_k = h_k := by linear_combination h_k * huv
    linarith

private lemma isCompact_triParamDomain {a' b' : ℝ} (k : ℕ) {h_k : ℝ} :
    IsCompact (triParamDomain a' b' k h_k) := by
  have hclosed : IsClosed (triParamDomain a' b' k h_k) := by
    have h1 : IsClosed {p : ℝ × ℝ | a' ≤ p.1} := isClosed_Ici.preimage continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | p.1 + (k : ℝ) * p.2 ≤ b'} :=
      isClosed_Iic.preimage (continuous_fst.add (continuous_const.mul continuous_snd))
    have h3 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_Ici.preimage continuous_snd
    have h4 : IsClosed {p : ℝ × ℝ | p.2 ≤ h_k} := isClosed_Iic.preimage continuous_snd
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : triParamDomain a' b' k h_k ⊆ Set.Icc a' b' ×ˢ Set.Icc 0 h_k := by
    intro p hp
    have hkn : (0 : ℝ) ≤ (k : ℝ) * p.2 := mul_nonneg (Nat.cast_nonneg k) hp.2.2.1
    exact ⟨⟨hp.1, by linarith [hp.2.1]⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma interior_nonempty_triParamDomain {a' b' : ℝ} (k : ℕ) {h_k : ℝ}
    (hh : 0 < h_k) (hgap : (k : ℝ) * h_k < b' - a') :
    (interior (triParamDomain a' b' k h_k)).Nonempty := by
  let ε : ℝ := (b' - a' - (k : ℝ) * h_k) / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let B : Set (ℝ × ℝ) := Set.Ioo (a' + ε) (b' - (k : ℝ) * h_k - ε) ×ˢ Set.Ioo 0 h_k
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_sub : B ⊆ triParamDomain a' b' k h_k := by
    intro p hp
    have hkn : (k : ℝ) * p.2 ≤ (k : ℝ) * h_k :=
      mul_le_mul_of_nonneg_left hp.2.2.le (Nat.cast_nonneg k)
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], hp.2.1.le, hp.2.2.le⟩
  refine ⟨(a' + 2 * ε, h_k / 2), interior_maximal hB_sub hB_open ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · linarith
  · dsimp only [ε]; linarith
  · positivity
  · linarith

private lemma uniqueDiffOn_triParamDomain {a' b' : ℝ} (k : ℕ) {h_k : ℝ}
    (hh : 0 < h_k) (hgap : (k : ℝ) * h_k < b' - a') :
    UniqueDiffOn ℝ (triParamDomain a' b' k h_k) :=
  uniqueDiffOn_convex (convex_triParamDomain a' b' k h_k)
    (interior_nonempty_triParamDomain k hh hgap)

private lemma uniqueDiffOn_triParamDomain_slice {a' b' : ℝ} (k : ℕ) {h_k : ℝ}
    (hgap : (k : ℝ) * h_k < b' - a') :
    ∀ p ∈ triParamDomain a' b' k h_k,
      UniqueDiffOn ℝ {t : ℝ | (t, p.2) ∈ triParamDomain a' b' k h_k} := by
  intro p hp
  have heq : {t : ℝ | (t, p.2) ∈ triParamDomain a' b' k h_k} =
      Set.Icc a' (b' - (k : ℝ) * p.2) := by
    ext t
    simp only [Set.mem_ofPred_eq, triParamDomain, Set.mem_Icc]
    constructor
    · rintro ⟨ht1, ht2, _, _⟩
      exact ⟨ht1, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      exact ⟨ht1, by linarith, hp.2.2.1, hp.2.2.2⟩
  rw [heq]
  have hlt : a' < b' - (k : ℝ) * p.2 := by
    have hkn : (k : ℝ) * p.2 ≤ (k : ℝ) * h_k :=
      mul_le_mul_of_nonneg_left hp.2.2.2 (Nat.cast_nonneg k)
    linarith
  exact uniqueDiffOn_Icc hlt

private lemma triParamDomain_shift_maps {a' b' : ℝ} (k : ℕ) {h_k h_next : ℝ}
    (hle : h_next ≤ h_k) :
    ∀ p ∈ triParamDomain a' b' (k + 1) h_next, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + θ * p.2, p.2) ∈ triParamDomain a' b' k h_k := by
  intro p hp θ hθ
  refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2.trans hle⟩
  · exact le_trans hp.1 (le_add_of_nonneg_right (mul_nonneg hθ.1 hp.2.2.1))
  · have hθp : θ * p.2 ≤ p.2 := mul_le_of_le_one_left hp.2.2.1 hθ.2
    have hcast : ((k : ℝ) + 1) * p.2 = (k : ℝ) * p.2 + p.2 := by ring
    have hkp := hp.2.1
    rw [Nat.cast_add, Nat.cast_one, hcast] at hkp
    linarith

private lemma sliceSmooth_of_contDiffOn_fst_fst {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : ℕ} (S : ℕ) {g : ℝ → F} {a' b' : ℝ} {P : Set (ℝ × ℝ)} {J : Set ℝ}
    (hP : ∀ p ∈ P, p.1 ∈ Set.Icc a' b') (hg : ContDiffOn ℝ R g (Set.Icc a' b')) :
    SliceSmooth R S (fun z : (ℝ × ℝ) × ℝ ↦ g z.1.1) P J := by
  have hcomp : ContDiffOn ℝ R (fun z : (ℝ × ℝ) × ℝ ↦ g z.1.1) (P ×ˢ J) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).contDiffOn.of_le le_top) fun z hz ↦ hP z.1 hz.1
  cases S with
  | zero => rw [sliceSmooth_zero_iff]; exact hcomp
  | succ S =>
      rw [sliceSmooth_succ_iff]
      exact ⟨hcomp, fun _ ↦ 0, sliceSmooth_zero_fn R S P J,
        fun x _ y _ ↦ hasDerivWithinAt_const y J (g x.1)⟩

private lemma neg_vadd_Icc (t₀ a b : ℝ) : -t₀ +ᵥ Set.Icc a b = Set.Icc (a - t₀) (b - t₀) := by
  ext y
  simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    constructor <;> linarith [hx.1, hx.2]
  · intro hy
    refine ⟨y + t₀, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩

private lemma iteratedDerivWithin_subset_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {f : ℝ → F} {s t : Set ℝ} (hst : s ⊆ t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) (hf : ContDiffOn ℝ m f t) :
    ∀ k ≤ m, ∀ x ∈ s, iteratedDerivWithin k f s x = iteratedDerivWithin k f t x := by
  intro k hk
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f t) t :=
        hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) ht
      have hdt : HasDerivWithinAt (iteratedDerivWithin k f t)
          (derivWithin (iteratedDerivWithin k f t) t x) t x :=
        (hdiff x (hst hx)).hasDerivWithinAt
      have hds : HasDerivWithinAt (iteratedDerivWithin k f s)
          (derivWithin (iteratedDerivWithin k f t) t x) s x :=
        (hdt.mono hst).congr (fun y hy ↦ ih hk_le y hy) (ih hk_le x hx)
      exact hds.derivWithin (hs x hx)

/-! ### 2. Inductive Lifting of Smooth Coordinate Representations -/

private lemma local_stability_step {r m n k : ℕ} (hkn : k < n)
    {U : Set (Grassmannian r m)} (φ : SmoothCoordChart r m U)
    {γ : ℝ → Grassmannian r m} {a' b' : ℝ}
    {S_dom : Set (GrassmannModelSpace r m)}
    {Ω_φ : Set (GrassmannModelSpace r m × GrassmannModelSpace r m)}
    {L_φ H_φ : GrassmannModelSpace r m × GrassmannModelSpace r m → GrassmannModelSpace r m}
    {B₀ : Set (GrassmannModelSpace r m)}
    (hB₀_open : IsOpen B₀) (hB₀_conv : Convex ℝ B₀) (hB₀_sub : B₀ ⊆ S_dom)
    (hΩ_open : IsOpen Ω_φ)
    (hL_cd : ContDiffOn ℝ ∞ L_φ (S_dom ×ˢ S_dom)) (hL_diag : ∀ u ∈ S_dom, L_φ (u, u) = 0)
    (hH_cd : ContDiffOn ℝ ∞ H_φ Ω_φ)
    (hH_L_eq : ∀ u ∈ S_dom, ∀ v ∈ S_dom, (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v)
    (hH_smul_eq : ∀ u ∈ S_dom, ∀ v ∈ S_dom, ∀ τ : ℝ, (u, τ • L_φ (u, v)) ∈ Ω_φ →
      H_φ (u, τ • L_φ (u, v)) =
        φ (glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ) ∧
      glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ ∈ U)
    (hγ_mem : ∀ t ∈ Set.Icc a' b', γ t ∈ U ∧ φ (γ t) ∈ B₀)
    {h_k δ_k : ℝ} (hh_k : 0 < h_k) (hδ_k : 0 < δ_k)
    (hgap_k : ((k + 1 : ℕ) : ℝ) * h_k < b' - a')
    {f_k : (ℝ × ℝ) × ℝ → GrassmannModelSpace r m}
    (hf_ss : SliceSmooth (n + 1 - k) (2 * n + 1 - k) f_k
      (triParamDomain a' b' k h_k) (Set.Icc (-δ_k) δ_k))
    (hf_B₀ : ∀ p ∈ triParamDomain a' b' k h_k, ∀ y ∈ Set.Icc (-δ_k) δ_k, f_k (p, y) ∈ B₀)
    (hf_base : ∀ t₀ ∈ Set.Icc a' b', f_k ((t₀, 0), 0) = φ (γ t₀))
    (hf_eq : ∀ p ∈ triParamDomain a' b' k h_k, ∀ y ∈ Set.Icc (-δ_k) δ_k, 0 < p.2 →
      giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2)) (fun i ↦ p.1 + (i : ℝ) * p.2) k 0
        (p.1 + y) ∈ U ∧
      f_k (p, y) = φ (giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2))
        (fun i ↦ p.1 + (i : ℝ) * p.2) k 0 (p.1 + y))) :
    ∃ (h_next δ_next : ℝ) (f_next : (ℝ × ℝ) × ℝ → GrassmannModelSpace r m),
      0 < h_next ∧ h_next ≤ h_k ∧ 0 < δ_next ∧
      SliceSmooth (n + 1 - (k + 1)) (2 * n + 1 - (k + 1)) f_next
        (triParamDomain a' b' (k + 1) h_next) (Set.Icc (-δ_next) δ_next) ∧
      (∀ p ∈ triParamDomain a' b' (k + 1) h_next, ∀ y ∈ Set.Icc (-δ_next) δ_next,
        f_next (p, y) ∈ B₀) ∧
      (∀ t₀ ∈ Set.Icc a' b', f_next ((t₀, 0), 0) = φ (γ t₀)) ∧
      (∀ p ∈ triParamDomain a' b' (k + 1) h_next, ∀ y ∈ Set.Icc (-δ_next) δ_next, 0 < p.2 →
        giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2)) (fun i ↦ p.1 + (i : ℝ) * p.2) (k + 1) 0
          (p.1 + y) ∈ U ∧
        f_next (p, y) = φ (giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2))
          (fun i ↦ p.1 + (i : ℝ) * p.2) (k + 1) 0 (p.1 + y))) := by
  let E := GrassmannModelSpace r m
  let h'_k : ℝ := min (h_k / 2) (δ_k / 2)
  let δ'_k : ℝ := δ_k / 2
  have hh'_pos : 0 < h'_k := lt_min (half_pos hh_k) (half_pos hδ_k)
  have hδ'_pos : 0 < δ'_k := half_pos hδ_k
  have hh'_le : h'_k ≤ h_k := (min_le_left _ _).trans (by linarith)
  have hgap_k' : (k : ℝ) * h_k < b' - a' := by
    have hle : (k : ℝ) * h_k ≤ ((k + 1 : ℕ) : ℝ) * h_k := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact mul_le_mul_of_nonneg_right this hh_k.le
    exact hle.trans_lt hgap_k
  have hgap_next' : ((k + 1 : ℕ) : ℝ) * h'_k < b' - a' :=
    (mul_le_mul_of_nonneg_left hh'_le (Nat.cast_nonneg _)).trans_lt hgap_k
  let P_k : Set (ℝ × ℝ) := triParamDomain a' b' k h_k
  let J_k : Set ℝ := Set.Icc (-δ_k) δ_k
  let P'_k : Set (ℝ × ℝ) := triParamDomain a' b' (k + 1) h'_k
  let J'_k : Set ℝ := Set.Icc (-δ'_k) δ'_k
  have hmaps' : ∀ p ∈ P'_k, ∀ y ∈ J'_k, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (p.1 + θ * p.2, p.2) ∈ P_k ∧ y - θ * p.2 ∈ J_k := by
    intro p hp y hy θ hθ
    refine ⟨triParamDomain_shift_maps k hh'_le p hp θ hθ, ?_⟩
    have hθp0 : 0 ≤ θ * p.2 := mul_nonneg hθ.1 hp.2.2.1
    have hθp1 : θ * p.2 ≤ δ_k / 2 :=
      (mul_le_of_le_one_left hp.2.2.1 hθ.2).trans (hp.2.2.2.trans (min_le_right _ _))
    have hy1 : -(δ_k / 2) ≤ y := hy.1
    have hy2 : y ≤ δ_k / 2 := hy.2
    exact ⟨by linarith, by linarith⟩
  have hR_eq : n + 1 - k = (n - k) + 1 := by omega
  have hS_eq : 2 * n + 1 - k = (2 * n - k) + 1 := by omega
  have hf_ss' : SliceSmooth ((n - k) + 1) ((2 * n - k) + 1) f_k P_k J_k := by
    rw [← hR_eq, ← hS_eq]
    exact hf_ss
  obtain ⟨Δ_k, hΔ_ss, hΔ_eq⟩ := sliceSmooth_hadamard_shift_sub (by linarith : -δ'_k < δ'_k)
    (convex_triParamDomain a' b' k h_k) (uniqueDiffOn_triParamDomain k hh_k hgap_k')
    (uniqueDiffOn_triParamDomain_slice k hgap_k') (convex_Icc (-δ_k) δ_k)
    (uniqueDiffOn_Icc (by linarith : -δ_k < δ_k))
    (convex_triParamDomain a' b' (k + 1) h'_k)
    (uniqueDiffOn_triParamDomain (k + 1) hh'_pos hgap_next') hmaps' hf_ss'
  let f_k_shift : (ℝ × ℝ) × ℝ → E := fun z ↦ f_k ((z.1.1 + z.1.2, z.1.2), z.2 - z.1.2)
  have hf_k_P' : SliceSmooth (n - k) (2 * n - k) f_k P'_k J'_k :=
    sliceSmooth_mono hf_ss' (Nat.le_succ _) (Nat.le_succ _)
      (fun p hp ↦ triParamDomain_shift_maps k hh'_le p hp 0 ⟨le_rfl, zero_le_one⟩ |>.imp
        (fun h ↦ by simpa using h) (fun h ↦ h) |> fun _ ↦
        ⟨hp.1, by
          have : (k : ℝ) * p.2 ≤ ((k + 1 : ℕ) : ℝ) * p.2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hp.2.2.1
          linarith [hp.2.1], hp.2.2.1, hp.2.2.2.trans hh'_le⟩)
      (Set.Icc_subset_Icc (by dsimp only [δ'_k]; linarith) (by dsimp only [δ'_k]; linarith))
  have hf_k_shift_ss : SliceSmooth (n - k) (2 * n - k) f_k_shift P'_k J'_k :=
    sliceSmooth_shift (fun p hp y hy ↦ hmaps' p hp y hy 1 ⟨zero_le_one, le_rfl⟩ |>
      fun h ↦ ⟨by simpa using h.1, by simpa using h.2⟩)
      (sliceSmooth_mono hf_ss' (Nat.le_succ _) (Nat.le_succ _) le_rfl le_rfl)
  let logMap_full : (E × E) × E → E := fun q ↦ logHadamardFactor L_φ q.1.1 q.1.2 q.2
  have hlogMap_cd : ContDiffOn ℝ ∞ logMap_full ((B₀ ×ˢ B₀) ×ˢ Set.univ) := by
    have hfac := contDiffOn_logHadamardFactor hB₀_open hB₀_conv
      (hL_cd.mono (Set.prod_mono hB₀_sub hB₀_sub))
    have hcomp : ContDiffOn ℝ ∞ (fun q : (E × E) × E ↦ logHadamardFactor L_φ q.1.1 q.1.2)
        ((B₀ ×ˢ B₀) ×ˢ Set.univ) :=
      hfac.comp contDiffOn_fst fun q hq ↦ hq.1
    exact hcomp.clm_apply contDiffOn_snd
  let w_k : (ℝ × ℝ) × ℝ → E := fun z ↦ logMap_full ((f_k z, f_k_shift z), Δ_k z)
  have hf_maps_B₀ : ∀ z ∈ P'_k ×ˢ J'_k, f_k z ∈ B₀ ∧ f_k_shift z ∈ B₀ := fun z hz ↦ by
    have hz0 := hmaps' z.1 hz.1 z.2 hz.2 0 ⟨le_rfl, zero_le_one⟩
    have hz1 := hmaps' z.1 hz.1 z.2 hz.2 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, add_zero, sub_zero, one_mul] at hz0 hz1
    exact ⟨hf_B₀ z.1 hz0.1 z.2 hz0.2, hf_B₀ (z.1.1 + z.1.2, z.1.2) hz1.1 (z.2 - z.1.2) hz1.2⟩
  have hw_ss : SliceSmooth (n - k) (2 * n - k) w_k P'_k J'_k :=
    sliceSmooth_comp_contDiffOn ((hB₀_open.prod hB₀_open).prod isOpen_univ) hlogMap_cd
      (sliceSmooth_prodMk (sliceSmooth_prodMk hf_k_P' hf_k_shift_ss) hΔ_ss)
      fun z hz ↦ ⟨⟨(hf_maps_B₀ z hz).1, (hf_maps_B₀ z hz).2⟩, Set.mem_univ _⟩
  let arg_k : (ℝ × ℝ) × ℝ → E × E := fun z ↦ (f_k z, ((k + 1 : ℝ)⁻¹) • (z.2 • w_k z))
  have harg_ss : SliceSmooth (n - k) (2 * n - k) arg_k P'_k J'_k :=
    sliceSmooth_prodMk hf_k_P' (sliceSmooth_const_smul _ (sliceSmooth_smul_snd hw_ss))
  have harg_cont : ContinuousOn arg_k (P'_k ×ˢ J'_k) :=
    (sliceSmooth_contDiffOn harg_ss).continuousOn
  let U_good : Set (E × E) := Ω_φ ∩ H_φ ⁻¹' B₀
  have hUgood_open : IsOpen U_good :=
    hH_cd.continuousOn.isOpen_inter_preimage hΩ_open hB₀_open
  let K₀ : Set ((ℝ × ℝ) × ℝ) := (Set.Icc a' b' ×ˢ {(0 : ℝ)}) ×ˢ {(0 : ℝ)}
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_Icc.prod isCompact_singleton).prod isCompact_singleton
  have hK₀_sub_dom : K₀ ⊆ P'_k ×ˢ J'_k := by
    rintro ⟨⟨t₀, u₁⟩, y⟩ ⟨⟨ht₀, hu₁⟩, hy⟩
    simp only [Set.mem_singleton_iff] at hu₁ hy
    subst hu₁; subst hy
    exact ⟨⟨ht₀.1, by simpa using ht₀.2, le_rfl, hh'_pos.le⟩,
      ⟨by linarith [hδ'_pos], hδ'_pos.le⟩⟩
  have hK₀_sub_good : K₀ ⊆ arg_k ⁻¹' U_good := by
    rintro ⟨⟨t₀, u₁⟩, y⟩ ⟨⟨ht₀, hu₁⟩, hy⟩
    simp only [Set.mem_singleton_iff] at hu₁ hy
    subst hu₁; subst hy
    have h0 : arg_k ((t₀, 0), 0) = (φ (γ t₀), 0) := by
      simp [arg_k, hf_base t₀ ht₀]
    have hφ_S : φ (γ t₀) ∈ S_dom := hB₀_sub (hγ_mem t₀ ht₀).2
    have hpair := hH_L_eq (φ (γ t₀)) hφ_S (φ (γ t₀)) hφ_S
    rw [hL_diag (φ (γ t₀)) hφ_S] at hpair
    rw [Set.mem_preimage, h0]
    exact ⟨hpair.1, by simpa only [Set.mem_preimage, hpair.2] using (hγ_mem t₀ ht₀).2⟩
  have hnhd_open : ∃ W : Set ((ℝ × ℝ) × ℝ),
      IsOpen W ∧ K₀ ⊆ W ∧ W ∩ (P'_k ×ˢ J'_k) ⊆ arg_k ⁻¹' U_good := by
    have hpt : ∀ z ∈ K₀, ∃ V : Set ((ℝ × ℝ) × ℝ),
        IsOpen V ∧ z ∈ V ∧ V ∩ (P'_k ×ˢ J'_k) ⊆ arg_k ⁻¹' U_good := fun z hz ↦ by
      have hcw := harg_cont z (hK₀_sub_dom hz)
      have hmem : arg_k ⁻¹' U_good ∈ 𝓝[P'_k ×ˢ J'_k] z :=
        hcw (hUgood_open.mem_nhds (hK₀_sub_good hz))
      rw [mem_nhdsWithin] at hmem
      obtain ⟨V, hV_open, hzV, hV_sub⟩ := hmem
      exact ⟨V, hV_open, hzV, hV_sub⟩
    choose V hV_open hzV hV_sub using hpt
    let W : Set ((ℝ × ℝ) × ℝ) := ⋃ z : K₀, V z.1 z.2
    refine ⟨W, isOpen_iUnion fun z ↦ hV_open z.1 z.2, fun z hz ↦
      Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzV z hz⟩, ?_⟩
    rintro w ⟨hwW, hwD⟩
    obtain ⟨z, hwVz⟩ := Set.mem_iUnion.1 hwW
    exact hV_sub z.1 z.2 ⟨hwVz, hwD⟩
  obtain ⟨W, hW_open, hK₀_W, hW_sub⟩ := hnhd_open
  obtain ⟨η, hη_pos, hη_sub⟩ := hK₀_compact.exists_thickening_subset_open hW_open hK₀_W
  let h_next : ℝ := min h'_k (η / 2)
  let δ_next : ℝ := min δ'_k (η / 2)
  have hh_next_pos : 0 < h_next := lt_min hh'_pos (half_pos hη_pos)
  have hδ_next_pos : 0 < δ_next := lt_min hδ'_pos (half_pos hη_pos)
  have hh_next_le' : h_next ≤ h'_k := min_le_left _ _
  have hh_next_le : h_next ≤ h_k := hh_next_le'.trans hh'_le
  have hδ_next_le' : δ_next ≤ δ'_k := min_le_left _ _
  let P_next : Set (ℝ × ℝ) := triParamDomain a' b' (k + 1) h_next
  let J_next : Set ℝ := Set.Icc (-δ_next) δ_next
  have hP_sub : P_next ⊆ P'_k := fun p hp ↦
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hh_next_le'⟩
  have hJ_sub : J_next ⊆ J'_k := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hmaps_good : ∀ z ∈ P_next ×ˢ J_next, arg_k z ∈ U_good := fun z hz ↦ by
    have hzD : z ∈ P'_k ×ˢ J'_k := ⟨hP_sub hz.1, hJ_sub hz.2⟩
    have hz1_Icc : z.1.1 ∈ Set.Icc a' b' := by
      have hkn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * z.1.2 :=
        mul_nonneg (Nat.cast_nonneg _) hz.1.2.2.1
      exact ⟨hz.1.1, by linarith [hz.1.2.1]⟩
    have hbase_K₀ : ((z.1.1, (0 : ℝ)), (0 : ℝ)) ∈ K₀ := ⟨⟨hz1_Icc, rfl⟩, rfl⟩
    have hdist_lt : dist z ((z.1.1, (0 : ℝ)), (0 : ℝ)) < η := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hη_pos, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1.2.2.1]
        exact hz.1.2.2.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))
      · rw [Real.dist_eq, sub_zero]
        exact (abs_le.2 ⟨by linarith [hz.2.1], hz.2.2⟩).trans_lt
          ((min_le_right _ _).trans_lt (by linarith))
    have hz_W : z ∈ W := hη_sub (Metric.mem_thickening_iff.2 ⟨_, hbase_K₀, hdist_lt⟩)
    exact hW_sub ⟨hz_W, hzD⟩
  let f_next : (ℝ × ℝ) × ℝ → E := fun z ↦ H_φ (arg_k z)
  have harg_ss_next : SliceSmooth (n - k) (2 * n - k) arg_k P_next J_next :=
    sliceSmooth_mono harg_ss le_rfl le_rfl hP_sub hJ_sub
  have hf_next_ss : SliceSmooth (n - k) (2 * n - k) f_next P_next J_next :=
    sliceSmooth_comp_contDiffOn hΩ_open hH_cd harg_ss_next fun z hz ↦ (hmaps_good z hz).1
  have hR_next : n + 1 - (k + 1) = n - k := by omega
  have hS_next : 2 * n + 1 - (k + 1) = 2 * n - k := by omega
  refine ⟨h_next, δ_next, f_next, hh_next_pos, hh_next_le, hδ_next_pos,
    hR_next.symm ▸ hS_next.symm ▸ hf_next_ss, ?_, ?_, ?_⟩
  · intro p hp y hy
    exact (hmaps_good (p, y) ⟨hp, hy⟩).2
  · intro t₀ ht₀
    have h0 : arg_k ((t₀, 0), 0) = (φ (γ t₀), 0) := by
      simp [arg_k, hf_base t₀ ht₀]
    have hφ_S : φ (γ t₀) ∈ S_dom := hB₀_sub (hγ_mem t₀ ht₀).2
    have hpair := hH_L_eq (φ (γ t₀)) hφ_S (φ (γ t₀)) hφ_S
    rw [hL_diag (φ (γ t₀)) hφ_S] at hpair
    dsimp only [f_next]
    rw [h0, hpair.2]
  · intro p hp y hy hp2
    have hpD : p ∈ P'_k := hP_sub hp
    have hyD : y ∈ J'_k := hJ_sub hy
    have hz0 := hmaps' p hpD y hyD 0 ⟨le_rfl, zero_le_one⟩
    have hz1 := hmaps' p hpD y hyD 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_mul, add_zero, sub_zero, one_mul] at hz0 hz1
    obtain ⟨hI₀_U, hf_I₀⟩ := hf_eq p hz0.1 y hz0.2 hp2
    obtain ⟨hI₁_U, hf_I₁⟩ := hf_eq (p.1 + p.2, p.2) hz1.1 (y - p.2) hz1.2 hp2
    let Yseq : ℕ → Grassmannian r m := fun i ↦ γ (p.1 + (i : ℝ) * p.2)
    let tseq : ℕ → ℝ := fun i ↦ p.1 + (i : ℝ) * p.2
    have hI₁_shift :
        giderIter (fun i ↦ γ (p.1 + p.2 + (i : ℝ) * p.2))
          (fun i ↦ p.1 + p.2 + (i : ℝ) * p.2) k 0 (p.1 + p.2 + (y - p.2)) =
        giderIter Yseq tseq k 1 (p.1 + y) := by
      have hY_rew : (fun i : ℕ ↦ γ (p.1 + p.2 + (i : ℝ) * p.2)) = fun i ↦ Yseq (i + 1) := by
        ext i; simp only [Yseq, Nat.cast_add, Nat.cast_one]; ring_nf
      have ht_rew : (fun i : ℕ ↦ p.1 + p.2 + (i : ℝ) * p.2) = fun i ↦ tseq (i + 1) := by
        ext i; simp only [tseq, Nat.cast_add, Nat.cast_one]; ring_nf
      have ht_eq : p.1 + p.2 + (y - p.2) = p.1 + y := by ring
      rw [hY_rew, ht_rew, ht_eq]
      exact giderIter_shift_step Yseq tseq k 0 (p.1 + y)
    rw [hI₁_shift] at hI₁_U hf_I₁
    set I₀ := giderIter Yseq tseq k 0 (p.1 + y)
    set I₁ := giderIter Yseq tseq k 1 (p.1 + y)
    have hf_B := hf_maps_B₀ (p, y) ⟨hpD, hyD⟩
    have hf₀_S : f_k (p, y) ∈ S_dom := hB₀_sub hf_B.1
    have hf₁_S : f_k_shift (p, y) ∈ S_dom := hB₀_sub hf_B.2
    have hfac := logHadamardFactor_apply_sub hB₀_open hB₀_conv
      (hL_cd.mono (Set.prod_mono hB₀_sub hB₀_sub)) hf_B.1 hf_B.2 (hL_diag _ hf₀_S)
    have hΔ := hΔ_eq p hpD y hyD
    change f_k_shift (p, y) - f_k (p, y) = p.2 • Δ_k (p, y) at hΔ
    let τ : ℝ := nevilleWeight tseq (k + 1) 0 (p.1 + y)
    have hτ_eq : τ = y / (((k + 1 : ℕ) : ℝ) * p.2) := by
      dsimp only [τ]
      rw [nevilleWeight_def]
      simp only [tseq, zero_add, Nat.cast_zero, zero_mul, add_zero]
      rw [add_sub_cancel_left, add_sub_cancel_left]
    have hsmul_eq : τ • L_φ (f_k (p, y), f_k_shift (p, y)) =
        ((k + 1 : ℝ)⁻¹) • (y • w_k (p, y)) := by
      rw [← hfac, hΔ]
      rw [ContinuousLinearMap.map_smul, smul_smul, smul_smul, hτ_eq]
      congr 1
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hp2_ne : p.2 ≠ 0 := hp2.ne'
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hk_ne, hp2_ne]
    have harg_mem : (f_k (p, y), τ • L_φ (f_k (p, y), f_k_shift (p, y))) ∈ Ω_φ := by
      rw [hsmul_eq]
      exact (hmaps_good (p, y) ⟨hp, hy⟩).1
    have hbridge := hH_smul_eq (f_k (p, y)) hf₀_S (f_k_shift (p, y)) hf₁_S τ harg_mem
    have hsymm₀ : φ.toOpenPartialHomeomorph.symm (f_k (p, y)) = I₀ := by
      rw [hf_I₀]; exact φ.left_inv hI₀_U
    have hsymm₁ : φ.toOpenPartialHomeomorph.symm (f_k_shift (p, y)) = I₁ := by
      change φ.toOpenPartialHomeomorph.symm (f_k ((p.1 + p.2, p.2), y - p.2)) = I₁
      rw [hf_I₁]; exact φ.left_inv hI₁_U
    rw [hsymm₀, hsymm₁] at hbridge
    have hgider_eq : giderIter Yseq tseq (k + 1) 0 (p.1 + y) = glerp I₀ I₁ τ := by
      rw [giderIter_succ]
    rw [hgider_eq]
    refine ⟨hbridge.2, ?_⟩
    dsimp only [f_next, arg_k]
    rw [← hsmul_eq]
    exact hbridge.1

private lemma local_stability_on_subinterval {r m n : ℕ} (hn : 1 ≤ n)
    {γ : ℝ → Grassmannian r m} {U : Set (Grassmannian r m)}
    (φ : SmoothCoordChart r m U) {a' b' : ℝ} (hab' : a' < b')
    (hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a' b'))
    {S_dom : Set (GrassmannModelSpace r m)}
    {Ω_φ : Set (GrassmannModelSpace r m × GrassmannModelSpace r m)}
    {L_φ H_φ : GrassmannModelSpace r m × GrassmannModelSpace r m → GrassmannModelSpace r m}
    {B₀ : Set (GrassmannModelSpace r m)}
    (hB₀_open : IsOpen B₀) (hB₀_conv : Convex ℝ B₀) (hB₀_sub : B₀ ⊆ S_dom)
    (hΩ_open : IsOpen Ω_φ)
    (hL_cd : ContDiffOn ℝ ∞ L_φ (S_dom ×ˢ S_dom)) (hL_diag : ∀ u ∈ S_dom, L_φ (u, u) = 0)
    (hH_cd : ContDiffOn ℝ ∞ H_φ Ω_φ)
    (hH_L_eq : ∀ u ∈ S_dom, ∀ v ∈ S_dom, (u, L_φ (u, v)) ∈ Ω_φ ∧ H_φ (u, L_φ (u, v)) = v)
    (hH_smul_eq : ∀ u ∈ S_dom, ∀ v ∈ S_dom, ∀ τ : ℝ, (u, τ • L_φ (u, v)) ∈ Ω_φ →
      H_φ (u, τ • L_φ (u, v)) =
        φ (glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ) ∧
      glerp (φ.toOpenPartialHomeomorph.symm u) (φ.toOpenPartialHomeomorph.symm v) τ ∈ U)
    (hγ_mem : ∀ t ∈ Set.Icc a' b', γ t ∈ U ∧ φ (γ t) ∈ B₀) :
    ∃ h_loc > 0, ∃ C_loc ≥ 0,
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_loc → Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        let F_h : ℝ → GrassmannModelSpace r m := fun t ↦ φ (gider Y tNodes t)
        ContDiffOn ℝ (n + 1 : ℕ) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) ∧
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          ‖iteratedDerivWithin (n + 1) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ C_loc := by
  let E := GrassmannModelSpace r m
  let h_init : ℝ := (b' - a') / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hh_init : 0 < h_init := div_pos (sub_pos.2 hab') (by positivity)
  have hgap_init : (n : ℝ) * h_init < b' - a' := by
    have heq : (n : ℝ) * h_init = (b' - a') / 2 := by
      dsimp only [h_init]
      field_simp [hn_pos.ne']
    linarith [sub_pos.2 hab']
  have hφγ_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (n + 1 : ℕ) (fun t ↦ φ (γ t)) (Set.Icc a' b') :=
    (φ.contMDiffOn_toFun.of_le (by simp)).comp hγ_cd fun t ht ↦ (hγ_mem t ht).1
  have hφγ_cd : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ φ (γ t)) (Set.Icc a' b') :=
    contMDiffOn_iff_contDiffOn.1 hφγ_md
  let f₀ : (ℝ × ℝ) × ℝ → E := fun z ↦ φ (γ z.1.1)
  have hf₀_ss : SliceSmooth (n + 1 - 0) (2 * n + 1 - 0) f₀
      (triParamDomain a' b' 0 h_init) (Set.Icc (-1) 1) := by
    simp only [Nat.sub_zero]
    exact sliceSmooth_of_contDiffOn_fst_fst (2 * n + 1)
      (fun (p : ℝ × ℝ) (hp : p ∈ triParamDomain a' b' 0 h_init) ↦
        ⟨hp.1, by simpa using hp.2.1⟩) hφγ_cd
  have hind : ∀ k ≤ n, ∃ (h_k δ_k : ℝ) (f_k : (ℝ × ℝ) × ℝ → E),
      0 < h_k ∧ h_k ≤ h_init ∧ 0 < δ_k ∧
      SliceSmooth (n + 1 - k) (2 * n + 1 - k) f_k
        (triParamDomain a' b' k h_k) (Set.Icc (-δ_k) δ_k) ∧
      (∀ p ∈ triParamDomain a' b' k h_k, ∀ y ∈ Set.Icc (-δ_k) δ_k, f_k (p, y) ∈ B₀) ∧
      (∀ t₀ ∈ Set.Icc a' b', f_k ((t₀, 0), 0) = φ (γ t₀)) ∧
      (∀ p ∈ triParamDomain a' b' k h_k, ∀ y ∈ Set.Icc (-δ_k) δ_k, 0 < p.2 →
        giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2)) (fun i ↦ p.1 + (i : ℝ) * p.2) k 0
          (p.1 + y) ∈ U ∧
        f_k (p, y) = φ (giderIter (fun i ↦ γ (p.1 + (i : ℝ) * p.2))
          (fun i ↦ p.1 + (i : ℝ) * p.2) k 0 (p.1 + y))) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨h_init, 1, f₀, hh_init, le_rfl, zero_lt_one, hf₀_ss, ?_, ?_, ?_⟩
        · intro p hp _ _
          exact (hγ_mem p.1 ⟨hp.1, by simpa using hp.2.1⟩).2
        · intro _ _; rfl
        · intro p hp _ _ _
          have hp_mem : p.1 ∈ Set.Icc a' b' := ⟨hp.1, by simpa using hp.2.1⟩
          rw [giderIter_zero]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          exact ⟨(hγ_mem p.1 hp_mem).1, rfl⟩
    | succ k ih =>
        obtain ⟨h_k, δ_k, f_k, hh_k, hh_k_le, hδ_k, hf_ss, hf_B₀, hf_base, hf_eq⟩ :=
          ih (Nat.le_of_succ_le hk)
        have hgap_k : ((k + 1 : ℕ) : ℝ) * h_k < b' - a' := by
          have h1 : ((k + 1 : ℕ) : ℝ) * h_k ≤ (n : ℝ) * h_init :=
            mul_le_mul (by exact_mod_cast hk) hh_k_le hh_k.le (Nat.cast_nonneg n)
          exact h1.trans_lt hgap_init
        obtain ⟨h_next, δ_next, f_next, hh_next, hle, hδ_next, hss, hB₀, hbase, heq⟩ :=
          local_stability_step (Nat.lt_of_succ_le hk) φ
            hB₀_open hB₀_conv hB₀_sub hΩ_open hL_cd hL_diag hH_cd hH_L_eq
            hH_smul_eq hγ_mem hh_k hδ_k hgap_k hf_ss hf_B₀ hf_base hf_eq
        exact ⟨h_next, δ_next, f_next, hh_next, hle.trans hh_k_le, hδ_next, hss, hB₀, hbase, heq⟩
  obtain ⟨h_n, δ_n, f_n, hh_n, _, hδ_n, hf_n, _, _, hf_eq_n⟩ := hind n le_rfl
  have hf_n' : SliceSmooth 1 (n + 1) f_n (triParamDomain a' b' n h_n) (Set.Icc (-δ_n) δ_n) := by
    rwa [show n + 1 - n = 1 by omega, show 2 * n + 1 - n = n + 1 by omega] at hf_n
  let P_n : Set (ℝ × ℝ) := triParamDomain a' b' n h_n
  let J_n : Set ℝ := Set.Icc (-δ_n) δ_n
  have hJn_lt : -δ_n < δ_n := by linarith
  have hJn_uniq : UniqueDiffOn ℝ J_n := uniqueDiffOn_Icc hJn_lt
  obtain ⟨g, hg_cont, hg_eq⟩ := sliceSmooth_iteratedDerivWithin hJn_uniq hf_n'
  have hPJ_comp : IsCompact (P_n ×ˢ J_n) :=
    (isCompact_triParamDomain n).prod isCompact_Icc
  have hp_a' : (a', (0 : ℝ)) ∈ P_n :=
    ⟨le_rfl, by simpa using hab'.le, le_rfl, hh_n.le⟩
  have hPJ_ne : (P_n ×ˢ J_n).Nonempty := ⟨((a', 0), 0), hp_a', ⟨by linarith, hδ_n.le⟩⟩
  obtain ⟨z_max, _, hz_max⟩ := hPJ_comp.exists_isMaxOn hPJ_ne hg_cont.norm
  let C_loc : ℝ := max ‖g z_max‖ 0
  have hC_nn : 0 ≤ C_loc := le_max_right _ _
  let h_loc : ℝ := min h_n (δ_n / (2 * (n : ℝ)))
  have hh_loc : 0 < h_loc := lt_min hh_n (div_pos hδ_n (by positivity))
  refine ⟨h_loc, hh_loc, C_loc, hC_nn, fun t₀ h hh hh_le hsub ↦ ?_⟩
  have hnh_pos : 0 < (n : ℝ) * h := mul_pos hn_pos hh
  have hnh_le_δ : (n : ℝ) * h ≤ δ_n := by
    have h1 : h ≤ δ_n / (2 * (n : ℝ)) := hh_le.trans (min_le_right _ _)
    have h2 : (n : ℝ) * h ≤ δ_n / 2 := by
      calc (n : ℝ) * h ≤ (n : ℝ) * (δ_n / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ = δ_n / 2 := by field_simp [hn_pos.ne']
    linarith
  have hp_mem : (t₀, h) ∈ P_n := by
    have ht₀_mem : t₀ ∈ Set.Icc a' b' :=
      hsub ⟨le_rfl, le_add_of_nonneg_right hnh_pos.le⟩
    have htn_mem : t₀ + (n : ℝ) * h ∈ Set.Icc a' b' :=
      hsub ⟨le_add_of_nonneg_right hnh_pos.le, le_rfl⟩
    exact ⟨ht₀_mem.1, htn_mem.2, hh.le, hh_le.trans (min_le_left _ _)⟩
  have hIcc_J : Set.Icc 0 ((n : ℝ) * h) ⊆ J_n :=
    Set.Icc_subset_Icc (by linarith) hnh_le_δ
  let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
  let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
  let F_h : ℝ → E := fun t ↦ φ (gider Y tNodes t)
  have hF_eq : Set.EqOn F_h (fun t ↦ f_n ((t₀, h), t - t₀)) (Set.Icc t₀ (t₀ + (n : ℝ) * h)) := by
    intro t ht
    have hy_mem : t - t₀ ∈ Set.Icc 0 ((n : ℝ) * h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h_fn := (hf_eq_n (t₀, h) hp_mem (t - t₀) (hIcc_J hy_mem) hh).2
    have ht_eq : t₀ + (t - t₀) = t := by ring
    rw [ht_eq] at h_fn
    dsimp only [F_h]
    rw [gider_def, giderIter_extendSeq_eq Y tNodes (fun i ↦ γ (t₀ + (i : ℝ) * h))
      (fun i ↦ t₀ + (i : ℝ) * h) (fun _ ↦ rfl) (fun _ ↦ rfl) n 0 (zero_add n).le t, ← h_fn]
  have hslice_Icc : ContDiffOn ℝ (n + 1 : ℕ) (fun y ↦ f_n ((t₀, h), y))
      (Set.Icc 0 ((n : ℝ) * h)) :=
    sliceSmooth_slice_contDiffOn hf_n' hp_mem hnh_pos hIcc_J
  have hslice_Jn : ContDiffOn ℝ (n + 1 : ℕ) (fun y ↦ f_n ((t₀, h), y)) J_n :=
    sliceSmooth_slice_contDiffOn hf_n' hp_mem hJn_lt le_rfl
  have hF_cd : ContDiffOn ℝ (n + 1 : ℕ) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) := by
    have hshift : ContDiffOn ℝ (n + 1 : ℕ) (fun t ↦ f_n ((t₀, h), t - t₀))
        (Set.Icc t₀ (t₀ + (n : ℝ) * h)) :=
      hslice_Icc.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hshift.congr hF_eq
  refine ⟨hF_cd, fun t ht ↦ ?_⟩
  have hcongr := iteratedDerivWithin_congr (n := n + 1) hF_eq ht
  have hcomp := congrFun (iteratedDerivWithin_comp_sub_const (n := n + 1)
    (f := fun y ↦ f_n ((t₀, h), y)) (s := Set.Icc t₀ (t₀ + (n : ℝ) * h)) t₀) t
  rw [neg_vadd_Icc, sub_self, add_sub_cancel_left] at hcomp
  have hy_mem : t - t₀ ∈ Set.Icc 0 ((n : ℝ) * h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_deriv := iteratedDerivWithin_subset_of_contDiffOn hIcc_J
    (uniqueDiffOn_Icc hnh_pos) hJn_uniq hslice_Jn (n + 1) le_rfl (t - t₀) hy_mem
  have hg_val := hg_eq (t₀, h) hp_mem (t - t₀) (hIcc_J hy_mem)
  change ‖iteratedDerivWithin (n + 1) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ C_loc
  rw [hcongr, hcomp, hsub_deriv, hg_val]
  exact (hz_max ⟨hp_mem, hIcc_J hy_mem⟩).trans (le_max_left _ _)

/-! ### 3. Local Coordinate Stability (Lemma 5.2, `\label{lemma:local_stability}`) -/

/-- **Local coordinate stability for `GIDER_n`**: under `GiderNormalAssumption γ K U a b n h₀`,
if $\gamma \in C^{n+1}([a, b])$, then for any smooth coordinate chart
$\phi : U \to \mathbb{R}^{r(m - r)}$ there exist $0 < h_{\lim} \le h_0$ and $C \ge 0$ such that
for every step $0 < h \le h_{\lim}$ and subinterval $[t_0, t_0 + n h] \subseteq [a, b]$, the
coordinate curve $F_h(t) = \phi(\mathrm{GIDER}_n(\gamma(t_0), \dots, \gamma(t_n); t))$ belongs
to $C^{n+1}([t_0, t_n]; \mathbb{R}^{r(m - r)})$ and satisfies $\|F_h^{(n+1)}(t)\| \le C$
uniformly for all $t \in [t_0, t_n]$. -/
theorem local_stability {r m : ℕ} {γ : ℝ → Grassmannian r m}
    {K U : Set (Grassmannian r m)} {a b : ℝ} {n : ℕ} {h₀ : ℝ}
    (hAssump : GiderNormalAssumption γ K U a b n h₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (GrassmannModel r m) (n + 1 : ℕ) γ (Set.Icc a b))
    (φ : SmoothCoordChart r m U) :
    ∃ h_lim > 0, h_lim ≤ h₀ ∧ ∃ C ≥ 0,
      ∀ (t₀ h : ℝ), 0 < h → h ≤ h_lim →
        Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a b →
        let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
        let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
        let F_h : ℝ → GrassmannModelSpace r m := fun t ↦ φ (gider Y tNodes t)
        ContDiffOn ℝ (n + 1 : ℕ) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) ∧
        ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
          ‖iteratedDerivWithin (n + 1) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨h₀, hAssump.h₀_pos, le_rfl, 0, le_rfl, fun t₀ h _ _ _ ↦ ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_add]
    have hF : (fun t ↦ φ (gider (fun i : Fin 1 ↦ γ (t₀ + (i : ℝ) * h))
        (fun i : Fin 1 ↦ t₀ + (i : ℝ) * h) t)) = fun _ ↦ φ (γ t₀) := by
      ext t; simp [gider_zero]
    refine ⟨?_, fun t _ ↦ ?_⟩
    · rw [hF]; exact contDiffOn_const
    · rw [hF, iteratedDerivWithin_const]; simp
  · have hpt : ∀ t_star ∈ Set.Icc a b, ∃ (η : ℝ) (h_loc C_loc : ℝ),
        0 < η ∧ 0 < h_loc ∧ 0 ≤ C_loc ∧
        let a' := max a (t_star - η / 2)
        let b' := min b (t_star + η / 2)
        a' < b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
        ∀ (t₀ h : ℝ), 0 < h → h ≤ h_loc → Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
          let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
          let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
          let F_h : ℝ → GrassmannModelSpace r m := fun t ↦ φ (gider Y tNodes t)
          ContDiffOn ℝ (n + 1 : ℕ) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) ∧
          ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
            ‖iteratedDerivWithin (n + 1) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ C_loc := by
      intro t_star ht_star
      have hγ_U : γ t_star ∈ U := hAssump.subset_U (hAssump.curve_mem_K t_star ht_star)
      obtain ⟨S₀, Ω_φ, L_φ, H_φ, hS₀_open, hΩ_open, hφ_S₀, _, _, hL_cd, hL_diag,
        hH_cd, hH_L_eq, hH_smul_eq⟩ := glerp_coord_chart_bridge φ hγ_U
      obtain ⟨ρ₀, hρ₀_pos, hB₀_sub⟩ := Metric.isOpen_iff.1 hS₀_open (φ (γ t_star)) hφ_S₀
      let B₀ := Metric.ball (φ (γ t_star)) ρ₀
      have hγ_cont : ContinuousOn γ (Set.Icc a b) := hγ.continuousOn
      have hφγ_cont : ContinuousOn (fun t ↦ φ (γ t)) (Set.Icc a b) :=
        φ.contMDiffOn_toFun.continuousOn.comp hγ_cont
          fun t ht ↦ hAssump.subset_U (hAssump.curve_mem_K t ht)
      have hcont_at := hφγ_cont t_star ht_star
      rw [ContinuousWithinAt, Metric.tendsto_nhds] at hcont_at
      obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.1 (hcont_at ρ₀ hρ₀_pos)
      let a' : ℝ := max a (t_star - η / 2)
      let b' : ℝ := min b (t_star + η / 2)
      have hab' : a' < b' := by
        simp only [a', b', lt_min_iff, max_lt_iff]
        refine ⟨⟨hAssump.hab, by linarith [ht_star.2]⟩,
          ⟨by linarith [ht_star.1], by linarith⟩⟩
      have hsub_ab : Set.Icc a' b' ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
      have hγ_mem : ∀ t ∈ Set.Icc a' b', γ t ∈ U ∧ φ (γ t) ∈ B₀ := fun t ht ↦ by
        have htab := hsub_ab ht
        have hdist : dist t t_star < η := by
          rw [Real.dist_eq, abs_lt]
          have h1 : t_star - η / 2 ≤ t := (le_max_right _ _).trans ht.1
          have h2 : t ≤ t_star + η / 2 := ht.2.trans (min_le_right _ _)
          constructor <;> linarith
        exact ⟨hAssump.subset_U (hAssump.curve_mem_K t htab), hη ⟨hdist, htab⟩⟩
      obtain ⟨h_loc, hh_loc, C_loc, hC_loc, hstab⟩ := local_stability_on_subinterval hn_pos φ hab'
        (hγ.mono hsub_ab) Metric.isOpen_ball (convex_ball _ _) hB₀_sub hΩ_open
        hL_cd hL_diag hH_cd hH_L_eq hH_smul_eq hγ_mem
      exact ⟨η, h_loc, C_loc, hη_pos, hh_loc, hC_loc, hab', hsub_ab, hstab⟩
    have hcov_ex : ∀ t_star : Set.Icc a b, ∃ (η h_loc C_loc : ℝ),
        0 < η ∧ 0 < h_loc ∧ 0 ≤ C_loc ∧
        let a' := max a (t_star.1 - η / 2)
        let b' := min b (t_star.1 + η / 2)
        a' < b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
        ∀ (t₀ h : ℝ), 0 < h → h ≤ h_loc → Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆ Set.Icc a' b' →
          let Y : Fin (n + 1) → Grassmannian r m := fun i ↦ γ (t₀ + (i : ℝ) * h)
          let tNodes : Fin (n + 1) → ℝ := fun i ↦ t₀ + (i : ℝ) * h
          let F_h : ℝ → GrassmannModelSpace r m := fun t ↦ φ (gider Y tNodes t)
          ContDiffOn ℝ (n + 1 : ℕ) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) ∧
          ∀ t ∈ Set.Icc t₀ (t₀ + (n : ℝ) * h),
            ‖iteratedDerivWithin (n + 1) F_h (Set.Icc t₀ (t₀ + (n : ℝ) * h)) t‖ ≤ C_loc :=
      fun t_star ↦ hpt t_star.1 t_star.2
    choose η h_loc C_loc hη_pos hh_loc hC_loc hab' hsub_ab hstab using hcov_ex
    let cov : Set.Icc a b → Set ℝ := fun t_star ↦ Metric.ball t_star.1 (η t_star / 2)
    have hcov_open : ∀ t_star : Set.Icc a b, IsOpen (cov t_star) := fun _ ↦ Metric.isOpen_ball
    have hcov_sub : Set.Icc a b ⊆ ⋃ t_star : Set.Icc a b, cov t_star := fun t ht ↦
      Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hη_pos ⟨t, ht⟩))⟩
    obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover cov hcov_open hcov_sub
    have hs_cov : Set.Icc a b ⊆ ⋃ t_star : s, cov t_star.1 := fun t ht ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs ht)
      obtain ⟨his, hti⟩ := Set.mem_iUnion.1 hi
      exact Set.mem_iUnion.2 ⟨⟨i, his⟩, hti⟩
    obtain ⟨δ_leb, hδ_leb, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (fun i : s ↦ hcov_open i.1) hs_cov
    have hs_ne : s.Nonempty := by
      have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hAssump.hab.le⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hs ha_mem)
      obtain ⟨his, _⟩ := Set.mem_iUnion.1 hi
      exact ⟨i, his⟩
    let h_fin : ℝ := s.inf' hs_ne fun i ↦ h_loc i
    have hh_fin : 0 < h_fin := (Finset.lt_inf'_iff hs_ne).2 fun i _ ↦ hh_loc i
    let C : ℝ := s.sup' hs_ne fun i ↦ C_loc i
    have hC_nn : 0 ≤ C := by
      obtain ⟨i₀, hi₀⟩ := hs_ne
      exact (hC_loc i₀).trans (Finset.le_sup' (fun i ↦ C_loc i) hi₀)
    let h_lim' : ℝ := min h₀ (min (δ_leb / (2 * (n : ℝ))) h_fin)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hh_lim' : 0 < h_lim' :=
      lt_min hAssump.h₀_pos (lt_min (div_pos hδ_leb (by positivity)) hh_fin)
    refine ⟨h_lim', hh_lim', min_le_left _ _, C, hC_nn, fun t₀ h hh hh_le hsub ↦ ?_⟩
    have ht₀_ab : t₀ ∈ Set.Icc a b :=
      hsub ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh.le)⟩
    obtain ⟨⟨i, his⟩, hi_ball⟩ := hleb t₀ ht₀_ab
    have hnh_lt : (n : ℝ) * h < δ_leb := by
      have h1 : h ≤ δ_leb / (2 * (n : ℝ)) :=
        hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : (n : ℝ) * h ≤ δ_leb / 2 := by
        calc (n : ℝ) * h ≤ (n : ℝ) * (δ_leb / (2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hn_pos'.le
          _ = δ_leb / 2 := by field_simp [hn_pos'.ne']
      linarith
    have hsub_i : Set.Icc t₀ (t₀ + (n : ℝ) * h) ⊆
        Set.Icc (max a (i.1 - η i / 2)) (min b (i.1 + η i / 2)) := fun t ht ↦ by
      have ht_ab := hsub ht
      have ht_dist : dist t t₀ < δ_leb := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        linarith [ht.2]
      have ht_cov := hi_ball ht_dist
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht_cov
      exact ⟨max_le ht_ab.1 (by linarith [ht_cov.1]), le_min ht_ab.2 (by linarith [ht_cov.2])⟩
    have hh_i : h ≤ h_loc i :=
      hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ his)))
    obtain ⟨hcd, hbd⟩ := hstab i t₀ h hh hh_i hsub_i
    exact ⟨hcd, fun t ht ↦ (hbd t ht).trans (Finset.le_sup' (fun j ↦ C_loc j) his)⟩

end Papers.arxiv_2606_16463
