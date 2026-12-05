module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space", arXiv:2605.29037,
   https://arxiv.org/abs/2605.29037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29037.Witnesses
public import Papers.arxiv_2605_29037.Minimal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Timelike Meridian Surfaces with Parallel Normalized Mean Curvature (Section 9)

Formalizes Section 9 (`L940-1128`, `\ref{Th:meridSurfParallelNorm}`,
`\ref{Th:meridSurfParallelNorm-2}`) of Bencheva and Milousheva (`arXiv:2605.29037v1`):
normal covariant derivatives of `H₀`, constant normal direction characterizations, repaired
Theorems 9.1 and 9.2 (Cases (i)–(iii)), and errata / Case (i) witnesses.
Errata: paper Theorems 9.1–9.2 omit `κ ≡ 0` (Case (ii)) and `b - a² = 0` / `a² - b = 0`, impose
spurious `c² ≠ κ²`, and mis-solve Case (ii) by confusing `t = f(u)` with arc-length `u`.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

/-! ### 1. Private Real-Analysis, Connection, and Analyticity Helpers -/

section PrivateHelpers
private lemma sign_const_of_ne_zero {I : Set ℝ} (hIc : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hne : ∀ u ∈ I, φ u ≠ 0) :
    (∀ u ∈ I, 0 < φ u) ∨ (∀ u ∈ I, φ u < 0) := by
  by_contra h; push Not at h; rcases h with ⟨⟨u₁, hu₁, h1⟩, ⟨u₂, hu₂, h2⟩⟩
  have hord := convex_iff_ordConnected.mp hIc
  rcases le_total u₁ u₂ with hle | hle
  · obtain ⟨u₀, hu₀, hz⟩ := intermediate_value_Icc hle (hφ.mono (hord.out hu₁ hu₂)) ⟨h1, h2⟩
    exact hne u₀ (hord.out hu₁ hu₂ hu₀) hz
  · obtain ⟨u₀, hu₀, hz⟩ := intermediate_value_Icc' hle (hφ.mono (hord.out hu₂ hu₁)) ⟨h1, h2⟩
    exact hne u₀ (hord.out hu₂ hu₁ hu₀) hz
private lemma eq_or_eq_neg_of_sq_one {I : Set ℝ} (hIc : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hsq : ∀ u ∈ I, φ u ^ 2 = 1) :
    (∀ u ∈ I, φ u = 1) ∨ (∀ u ∈ I, φ u = -1) :=
  (sign_const_of_ne_zero hIc hφ fun u hu h0 ↦ by simpa [h0] using hsq u hu).imp
    (fun h u hu ↦ (sq_eq_one_iff.mp (hsq u hu)).resolve_right (by linarith [h u hu]))
    fun h u hu ↦ (sq_eq_one_iff.mp (hsq u hu)).resolve_left (by linarith [h u hu])
private lemma sq_norm_unit_sign {I : Set ℝ} (hIc : Convex ℝ I) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ I) (hne : ∀ u ∈ I, φ u ≠ 0) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ u ∈ I, φ u / Real.sqrt (φ u ^ 2) = s :=
  (sign_const_of_ne_zero hIc hφ hne).elim
    (fun hp ↦ ⟨1, one_pow 2, fun u hu ↦ by rw [Real.sqrt_sq (hp u hu).le, div_self (hne u hu)]⟩)
    fun hn ↦ ⟨-1, by norm_num, fun u hu ↦ by
      rw [← neg_sq (φ u), Real.sqrt_sq (by linarith [hn u hu]), div_neg, div_self (hne u hu)]⟩
private lemma const_of_cont_on_closure {P : ℝ → ℝ} {S : Set ℝ} {u c : ℝ}
    (hcont : ContinuousAt P u) (hu : u ∈ closure S) (hS : ∀ w ∈ S, P w = c) : P u = c :=
  have := mem_closure_iff_nhdsWithin_neBot.mp hu
  tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) <|
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hS w hw).symm)
private lemma normSum_pos_of_ne {k p : ℝ} (h : k ≠ 0 ∨ p ≠ 0) : 0 < k ^ 2 + p ^ 2 :=
  h.elim (fun _ ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ‹_›) (sq_nonneg _))
    (fun _ ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ‹_›))
private lemma unit_norm_coeffs_sq {c k p : ℝ} (hc : c = 1 ∨ c = -1) (h : 0 < k ^ 2 + p ^ 2) :
    (c * k / Real.sqrt (k ^ 2 + p ^ 2)) ^ 2 + (-(p / Real.sqrt (k ^ 2 + p ^ 2))) ^ 2 = 1 := by
  have hc2 : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  rw [neg_sq, div_pow, div_pow, mul_pow, hc2, one_mul, ← add_div, Real.sq_sqrt h.le, div_self h.ne']
private lemma is_const_prod {I J : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I) (hJo : IsOpen J)
    (hJc : Convex ℝ J) {F : ℝ → ℝ → ℝ}
    (hdu : ∀ u ∈ I, ∀ v ∈ J, DifferentiableAt ℝ (fun s ↦ F s v) u ∧ deriv (fun s ↦ F s v) u = 0)
    (hdv : ∀ u ∈ I, ∀ v ∈ J, DifferentiableAt ℝ (fun t ↦ F u t) v ∧ deriv (fun t ↦ F u t) v = 0)
    {u u₀ v v₀ : ℝ} (hu : u ∈ I) (hu₀ : u₀ ∈ I) (hv : v ∈ J) (hv₀ : v₀ ∈ J) : F u v = F u₀ v₀ :=
  (hIo.is_const_of_deriv_eq_zero hIc.isPreconnected (fun _ hs ↦
      (hdu _ hs v hv).1.differentiableWithinAt) (fun _ hs ↦ (hdu _ hs v hv).2) hu hu₀).trans <|
    hJo.is_const_of_deriv_eq_zero hJc.isPreconnected (fun _ ht ↦
      (hdv u₀ hu₀ _ ht).1.differentiableWithinAt) (fun _ ht ↦ (hdv u₀ hu₀ _ ht).2) hv hv₀
private lemma normCoeff_diff {I J : Set ℝ} {k p : ℝ → ℝ}
    (hk : ∀ {v}, v ∈ J → DifferentiableAt ℝ k v) (hp : ∀ {u}, u ∈ I → DifferentiableAt ℝ p u)
    (hr : ∀ u ∈ I, ∀ v ∈ J, 0 < k v ^ 2 + p u ^ 2) {c : ℝ} :
    (∀ u ∈ I, ∀ v ∈ J, DifferentiableAt ℝ (fun s ↦ c * k v / Real.sqrt (k v ^ 2 + p s ^ 2)) u ∧
      DifferentiableAt ℝ (fun s ↦ -(p s / Real.sqrt (k v ^ 2 + p s ^ 2))) u) ∧
    (∀ u ∈ I, ∀ v ∈ J, DifferentiableAt ℝ (fun t ↦ c * k t / Real.sqrt (k t ^ 2 + p u ^ 2)) v ∧
      DifferentiableAt ℝ (fun t ↦ -(p u / Real.sqrt (k t ^ 2 + p u ^ 2))) v) := by
  refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hD := ((differentiableAt_const _).fun_add ((hp hu).pow 2)).sqrt (hr u hu v hv).ne'
    exact ⟨(differentiableAt_const _).fun_div hD (Real.sqrt_pos.mpr (hr u hu v hv)).ne',
      ((hp hu).fun_div hD (Real.sqrt_pos.mpr (hr u hu v hv)).ne').neg⟩
  · have hD := (((hk hv).pow 2).fun_add (differentiableAt_const _)).sqrt (hr u hu v hv).ne'
    exact ⟨((hk hv).const_mul c).fun_div hD (Real.sqrt_pos.mpr (hr u hu v hv)).ne',
      ((differentiableAt_const _).fun_div hD (Real.sqrt_pos.mpr (hr u hu v hv)).ne').neg⟩
private lemma normCoeff_eq_of_const_dir {N1 N2 H0 : Fin 4 → ℝ}
    (hN_lin : ∀ {c₁ c₂ : ℝ}, c₁ • N1 + c₂ • N2 = 0 ↔ c₁ = 0 ∧ c₂ = 0) {c k p α β : ℝ}
    (hH0 : H0 = (c * k / Real.sqrt (k ^ 2 + p ^ 2)) • N1 +
      (-(p / Real.sqrt (k ^ 2 + p ^ 2))) • N2) (hnorm : H0 = α • N1 + β • N2) :
    c * (k / Real.sqrt (k ^ 2 + p ^ 2)) = α ∧ -(p / Real.sqrt (k ^ 2 + p ^ 2)) = β :=
  (hN_lin.mp (show (c * (k / Real.sqrt (k ^ 2 + p ^ 2)) - α) • N1 +
      (-(p / Real.sqrt (k ^ 2 + p ^ 2)) - β) • N2 = 0 by
    ext i; have hi := congrFun (hnorm.symm.trans hH0) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [← mul_div_assoc]; linarith)).imp sub_eq_zero.mp sub_eq_zero.mp
private lemma norm_coeffs_cases {I J : Set ℝ} (hIn : I.Nonempty) (hJn : J.Nonempty)
    {k p : ℝ → ℝ} {D : ℝ → ℝ → ℝ} {ε α β : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hD : ∀ u ∈ I, ∀ v ∈ J, 0 < D u v)
    (hc : ∀ u ∈ I, ∀ v ∈ J, ε * (k v / D u v) = α ∧ -(p u / D u v) = β) :
    (β = 0 → ∀ u ∈ I, p u = 0) ∧ (α = 0 → ∀ v ∈ J, k v = 0) ∧ (α ≠ 0 → β ≠ 0 → ∃ u₀ ∈ I,
      ∃ v₀ ∈ J, k v₀ ≠ 0 ∧ p u₀ ≠ 0 ∧ (∀ v ∈ J, k v = k v₀) ∧ (∀ u ∈ I, p u = p u₀)) := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨u₀, hu₀⟩ := hIn; obtain ⟨v₀, hv₀⟩ := hJn
  refine ⟨fun hβ u hu ↦ by simpa [hβ, (hD u hu v₀ hv₀).ne'] using (hc u hu v₀ hv₀).2,
    fun hα v hv ↦ by simpa [hα, hε0, (hD u₀ hu₀ v hv).ne'] using (hc u₀ hu₀ v hv).1, fun hα hβ ↦ ?_⟩
  have hcr : ∀ u ∈ I, ∀ v ∈ J, ε * β * k v = -(α * p u) := fun u hu v hv ↦ by
    have ⟨ha, hb⟩ := hc u hu v hv; have hD0 := (hD u hu v hv).ne'
    rw [← mul_div_assoc, div_eq_iff hD0] at ha
    rw [(div_eq_iff hD0).mp (by linarith [hb] : p u / D u v = -β)]; linear_combination β * ha
  exact ⟨u₀, hu₀, v₀, hv₀, fun h0 ↦ hα (by simpa [h0] using (hc u₀ hu₀ v₀ hv₀).1.symm),
    fun h0 ↦ hβ (by simpa [h0] using (hc u₀ hu₀ v₀ hv₀).2.symm), fun v hv ↦ mul_left_cancel₀
      (mul_ne_zero hε0 hβ) ((hcr u₀ hu₀ v hv).trans (hcr u₀ hu₀ v₀ hv₀).symm),
    fun u hu ↦ mul_left_cancel₀ hα (by linarith [hcr u hu v₀ hv₀, hcr u₀ hu₀ v₀ hv₀])⟩
private lemma firstKind_normConnX_congr {S : FirstKindMeridianSurface} (F G : ℝ → ℝ → Fin 4 → ℝ)
    {u v : ℝ} (h : (fun s ↦ F s v) =ᶠ[nhds u] fun s ↦ G s v) :
    S.normConnX F u v = S.normConnX G u v := by simp only [FirstKindMeridianSurface.normConnX_def,
  FirstKindMeridianSurface.covDerivX_def, partialU_def, h.deriv_eq]
private lemma firstKind_normConnY_congr {S : FirstKindMeridianSurface} (F G : ℝ → ℝ → Fin 4 → ℝ)
    {u v : ℝ} (h : (fun t ↦ F u t) =ᶠ[nhds v] fun t ↦ G u t) :
    S.normConnY F u v = S.normConnY G u v := by simp only [FirstKindMeridianSurface.normConnY_def,
  FirstKindMeridianSurface.covDerivY_def, partialV_def, h.deriv_eq]
private lemma secondKind_normConnX_congr {S : SecondKindMeridianSurface} (F G : ℝ → ℝ → Fin 4 → ℝ)
    {u v : ℝ} (h : (fun s ↦ F s v) =ᶠ[nhds u] fun s ↦ G s v) :
    S.normConnX F u v = S.normConnX G u v := by simp only [SecondKindMeridianSurface.normConnX_def,
  SecondKindMeridianSurface.covDerivX_def, partialU_def, h.deriv_eq]
private lemma secondKind_normConnY_congr {S : SecondKindMeridianSurface} (F G : ℝ → ℝ → Fin 4 → ℝ)
    {u v : ℝ} (h : (fun t ↦ F u t) =ᶠ[nhds v] fun t ↦ G u t) :
    S.normConnY F u v = S.normConnY G u v := by simp only [SecondKindMeridianSurface.normConnY_def,
  SecondKindMeridianSurface.covDerivY_def, partialV_def, h.deriv_eq]

section GenSurface
variable {I J : Set ℝ} {f k P : ℝ → ℝ} {N1 N2 : ℝ → ℝ → Fin 4 → ℝ}
  {nX nY : (ℝ → ℝ → Fin 4 → ℝ) → ℝ → ℝ → Fin 4 → ℝ} {c : ℝ}
  (hIo : IsOpen I) (hJo : IsOpen J) (hf_pos : ∀ u ∈ I, 0 < f u)
  (hnX_eq : ∀ F G : ℝ → ℝ → Fin 4 → ℝ, ∀ {u v},
    (fun s ↦ F s v) =ᶠ[nhds u] (fun s ↦ G s v) → nX F u v = nX G u v)
  (hnY_eq : ∀ F G : ℝ → ℝ → Fin 4 → ℝ, ∀ {u v},
    (fun t ↦ F u t) =ᶠ[nhds v] (fun t ↦ G u t) → nY F u v = nY G u v)
  (hnX_lin : ∀ {u v : ℝ} {α β : ℝ → ℝ → ℝ}, u ∈ I → v ∈ J → DifferentiableAt ℝ (fun s ↦ α s v) u →
    DifferentiableAt ℝ (fun s ↦ β s v) u → nX (fun s t ↦ α s t • N1 s t + β s t • N2 s t) u v =
      deriv (fun s ↦ α s v) u • N1 u v + deriv (fun s ↦ β s v) u • N2 u v)
  (hnY_lin : ∀ {u v : ℝ} {α β : ℝ → ℝ → ℝ}, u ∈ I → v ∈ J → DifferentiableAt ℝ (fun t ↦ α u t) v →
    DifferentiableAt ℝ (fun t ↦ β u t) v → nY (fun s t ↦ α s t • N1 s t + β s t • N2 s t) u v =
      ((f u)⁻¹ * deriv (fun t ↦ α u t) v) • N1 u v + ((f u)⁻¹ * deriv (fun t ↦ β u t) v) • N2 u v)
  (hN_lin : ∀ {u v : ℝ}, u ∈ I → v ∈ J → ∀ {c₁ c₂ : ℝ},
    c₁ • N1 u v + c₂ • N2 u v = 0 ↔ c₁ = 0 ∧ c₂ = 0)
include hIo hJo hf_pos hnX_eq hnY_eq hnX_lin hnY_lin hN_lin
omit hJo hf_pos hnY_eq hnY_lin hN_lin in
private lemma normConnX_H0_gen {H0 : ℝ → ℝ → Fin 4 → ℝ}
    (hk : ∀ {v}, v ∈ J → DifferentiableAt ℝ k v) (hP : ∀ {u}, u ∈ I → DifferentiableAt ℝ P u)
    (hr : ∀ u ∈ I, ∀ v ∈ J, 0 < k v ^ 2 + P u ^ 2)
    (hH0 : ∀ u ∈ I, ∀ v ∈ J, H0 u v = (c * k v / Real.sqrt (k v ^ 2 + P u ^ 2)) • N1 u v +
      (-(P u / Real.sqrt (k v ^ 2 + P u ^ 2))) • N2 u v) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    nX H0 u v = deriv (fun s ↦ c * k v / Real.sqrt (k v ^ 2 + P s ^ 2)) u • N1 u v +
      deriv (fun s ↦ -(P s / Real.sqrt (k v ^ 2 + P s ^ 2))) u • N2 u v :=
  have hd := (normCoeff_diff (c := c) hk hP hr).1 u hu v hv
  (hnX_eq H0 (fun s t ↦ (c * k t / Real.sqrt (k t ^ 2 + P s ^ 2)) • N1 s t +
    (-(P s / Real.sqrt (k t ^ 2 + P s ^ 2))) • N2 s t) (Filter.eventuallyEq_of_mem
    (hIo.mem_nhds hu) fun _ hs ↦ hH0 _ hs v hv)).trans (hnX_lin hu hv hd.1 hd.2)
omit hIo hf_pos hnX_eq hnX_lin hN_lin in
private lemma normConnY_H0_gen {H0 : ℝ → ℝ → Fin 4 → ℝ}
    (hk : ∀ {v}, v ∈ J → DifferentiableAt ℝ k v) (hP : ∀ {u}, u ∈ I → DifferentiableAt ℝ P u)
    (hr : ∀ u ∈ I, ∀ v ∈ J, 0 < k v ^ 2 + P u ^ 2)
    (hH0 : ∀ u ∈ I, ∀ v ∈ J, H0 u v = (c * k v / Real.sqrt (k v ^ 2 + P u ^ 2)) • N1 u v +
      (-(P u / Real.sqrt (k v ^ 2 + P u ^ 2))) • N2 u v) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    nY H0 u v = ((f u)⁻¹ * deriv (fun t ↦ c * k t / Real.sqrt (k t ^ 2 + P u ^ 2)) v) • N1 u v +
      ((f u)⁻¹ * deriv (fun t ↦ -(P u / Real.sqrt (k t ^ 2 + P u ^ 2))) v) • N2 u v :=
  have hd := (normCoeff_diff (c := c) hk hP hr).2 u hu v hv
  (hnY_eq H0 (fun s t ↦ (c * k t / Real.sqrt (k t ^ 2 + P s ^ 2)) • N1 s t +
    (-(P s / Real.sqrt (k t ^ 2 + P s ^ 2))) • N2 s t) (Filter.eventuallyEq_of_mem
    (hJo.mem_nhds hv) fun _ ht ↦ hH0 u hu _ ht)).trans (hnY_lin hu hv hd.1 hd.2)
private lemma hasParallelNormMeanCurv_iff_gen (hIc : Convex ℝ I) (hIn : I.Nonempty)
    (hJc : Convex ℝ J) (hJn : J.Nonempty) {H0 : ℝ → ℝ → Fin 4 → ℝ} (hc : c = 1 ∨ c = -1)
    (hk : ∀ {v}, v ∈ J → DifferentiableAt ℝ k v) (hP : ∀ {u}, u ∈ I → DifferentiableAt ℝ P u)
    (hH0 : ∀ u ∈ I, ∀ v ∈ J, 0 < k v ^ 2 + P u ^ 2 → H0 u v = (c * k v /
      Real.sqrt (k v ^ 2 + P u ^ 2)) • N1 u v + (-(P u / Real.sqrt (k v ^ 2 + P u ^ 2))) • N2 u v)
    {hnz_prop : Prop} (hr : hnz_prop → ∀ u ∈ I, ∀ v ∈ J, 0 < k v ^ 2 + P u ^ 2) :
    (hnz_prop ∧ ∀ u ∈ I, ∀ v ∈ J, nX H0 u v = 0 ∧ nY H0 u v = 0) ↔ hnz_prop ∧
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ ∀ u ∈ I, ∀ v ∈ J, H0 u v = α • N1 u v + β • N2 u v := by
  let A u v := c * k v / Real.sqrt (k v ^ 2 + P u ^ 2)
  let B u v := -(P u / Real.sqrt (k v ^ 2 + P u ^ 2))
  refine ⟨fun ⟨hnz, hconn⟩ ↦ ?_, fun ⟨hnz, α, β, _, hco⟩ ↦ ⟨hnz, fun u hu v hv ↦ ?_⟩⟩
  · have hrad := hr hnz; have hd := normCoeff_diff (c := c) hk hP hrad
    have hH0' := fun u hu v hv ↦ hH0 u hu v hv (hrad u hu v hv)
    have hz : ∀ u ∈ I, ∀ v ∈ J, (deriv (fun s ↦ A s v) u = 0 ∧ deriv (fun s ↦ B s v) u = 0) ∧
        (deriv (fun t ↦ A u t) v = 0 ∧ deriv (fun t ↦ B u t) v = 0) := fun u hu v hv ↦ by
      have ⟨hx, hy⟩ := hconn u hu v hv
      rw [normConnX_H0_gen hIo hnX_eq hnX_lin hk hP hrad hH0' hu hv, hN_lin hu hv] at hx
      rw [normConnY_H0_gen hJo hnY_eq hnY_lin hk hP hrad hH0' hu hv, hN_lin hu hv] at hy
      simp only [mul_eq_zero, inv_eq_zero, (hf_pos u hu).ne', false_or] at hy; exact ⟨hx, hy⟩
    obtain ⟨u₀, hu₀⟩ := hIn; obtain ⟨v₀, hv₀⟩ := hJn
    exact ⟨hnz, A u₀ v₀, B u₀ v₀, unit_norm_coeffs_sq hc (hrad u₀ hu₀ v₀ hv₀), fun u hu v hv ↦
      (hH0' u hu v hv).trans <| congrArg₂ (fun a b ↦ a • N1 u v + b • N2 u v)
        (is_const_prod hIo hIc hJo hJc (fun _ hs _ ht ↦ ⟨(hd.1 _ hs _ ht).1, (hz _ hs _ ht).1.1⟩)
          (fun _ hs _ ht ↦ ⟨(hd.2 _ hs _ ht).1, (hz _ hs _ ht).2.1⟩) hu hu₀ hv hv₀)
        (is_const_prod hIo hIc hJo hJc (fun _ hs _ ht ↦ ⟨(hd.1 _ hs _ ht).2, (hz _ hs _ ht).1.2⟩)
          (fun _ hs _ ht ↦ ⟨(hd.2 _ hs _ ht).2, (hz _ hs _ ht).2.2⟩) hu hu₀ hv hv₀)⟩
  · let C s t := α • N1 s t + β • N2 s t
    exact ⟨by rw [hnX_eq H0 C (Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) fun _ hs ↦
      hco _ hs v hv), hnX_lin hu hv (differentiableAt_const _) (differentiableAt_const _)]; simp,
      by rw [hnY_eq H0 C (Filter.eventuallyEq_of_mem (hJo.mem_nhds hv) fun _ ht ↦
      hco u hu _ ht), hnY_lin hu hv (differentiableAt_const _) (differentiableAt_const _)]; simp⟩

private lemma pnm_not_pmc_of_gen (hIc : Convex ℝ I) (hIn : I.Nonempty) (hJc : Convex ℝ J)
    (hJn : J.Nonempty) {H H0 : ℝ → ℝ → Fin 4 → ℝ} (HasPNM HasPMC : Prop) (hc : c = 1 ∨ c = -1)
    (hf_diff : ∀ {u}, u ∈ I → DifferentiableAt ℝ f u)
    (hk_diff : ∀ {v}, v ∈ J → DifferentiableAt ℝ k v)
    (hP_diff : ∀ {u}, u ∈ I → DifferentiableAt ℝ P u)
    (hH : ∀ u ∈ I, ∀ v ∈ J, H u v = (c * k v / (2 * f u)) • N1 u v + (-(P u / (2 * f u))) • N2 u v)
    (hH0 : ∀ {u v : ℝ}, u ∈ I → v ∈ J → H u v ≠ 0 → H0 u v = (c * k v /
      Real.sqrt (k v ^ 2 + P u ^ 2)) • N1 u v + (-(P u / Real.sqrt (k v ^ 2 + P u ^ 2))) • N2 u v)
    (hPNM_iff : HasPNM ↔ (∀ u ∈ I, ∀ v ∈ J, H u v ≠ 0) ∧
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ ∀ u ∈ I, ∀ v ∈ J, H0 u v = α • N1 u v + β • N2 u v)
    (hPMC_conn : HasPMC ↔ ∀ u ∈ I, ∀ v ∈ J, nX H u v = 0 ∧ nY H u v = 0)
    (hP0_fne : (∀ u ∈ I, P u = 0) → ∃ u ∈ I, deriv f u ≠ 0) :
    HasPNM ∧ ¬ HasPMC ↔ ((∀ v ∈ J, k v ≠ 0) ∧ ∀ u ∈ I, P u = 0) ∨
      ((∀ v ∈ J, k v = 0) ∧ (∀ u ∈ I, P u ≠ 0) ∧ ¬ ∃ c₀ : ℝ, ∀ u ∈ I, P u / (2 * f u) = c₀) ∨
      (∃ k₀ c₁ : ℝ, k₀ ≠ 0 ∧ c₁ ≠ 0 ∧ (∀ v ∈ J, k v = k₀) ∧ (∃ u ∈ I, deriv f u ≠ 0) ∧
        ∀ u ∈ I, P u = c₁) := by
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hH_ne : ∀ {u v}, u ∈ I → v ∈ J → (H u v ≠ 0 ↔ k v ≠ 0 ∨ P u ≠ 0) := fun hu hv ↦ by
    rw [ne_eq, hH _ hu _ hv, hN_lin hu hv]; simp [hc0, (hf_pos _ hu).ne', imp_iff_not_or]
  have hH0' {u v} (hu : u ∈ I) (hv : v ∈ J) (hp : 0 < k v ^ 2 + P u ^ 2) := hH0 hu hv <|
    (hH_ne hu hv).mpr <| not_and_or.mp fun ⟨hk, hP⟩ ↦ by rw [hk, hP] at hp; norm_num at hp
  have hPMC_iff : HasPMC ↔ (∃ k₀ : ℝ, ∀ v ∈ J, k v = k₀) ∧
      (∀ u ∈ I, ∀ v ∈ J, k v * deriv f u = 0) ∧ (∃ c₀ : ℝ, ∀ u ∈ I, P u / (2 * f u) = c₀) := by
    let G s t := (c * k t / (2 * f s)) • N1 s t + (-(P s / (2 * f s))) • N2 s t
    have hbu : ∀ {u}, u ∈ I → DifferentiableAt ℝ (fun s ↦ -(P s / (2 * f s))) u := fun hu ↦
      ((hP_diff hu).fun_div ((hf_diff hu).const_mul 2) (by linarith [hf_pos _ hu])).neg
    have hcX : ∀ {u v}, u ∈ I → v ∈ J → nX H u v = (-(c * k v * deriv f u) / (2 * f u ^ 2)) •
        N1 u v + deriv (fun s ↦ -(P s / (2 * f s))) u • N2 u v := fun {u v} hu hv ↦ by
      have ha : HasDerivAt (fun s ↦ c * k v / (2 * f s))
          (-(c * k v * deriv f u) / (2 * f u ^ 2)) u :=
        ((hasDerivAt_const u (c * k v)).fun_div ((hf_diff hu).hasDerivAt.const_mul 2)
          (by linarith [hf_pos _ hu])).congr_deriv (by field_simp [(hf_pos _ hu).ne']; ring)
      rw [hnX_eq H G (Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) fun _ hs ↦ hH _ hs _ hv),
        hnX_lin hu hv ha.differentiableAt (hbu hu), ha.deriv]
    have hcY : ∀ {u v}, u ∈ I → v ∈ J → nY H u v = ((f u)⁻¹ * (c * deriv k v / (2 * f u))) •
        N1 u v + (0 : ℝ) • N2 u v := fun {u v} hu hv ↦ by
      have ha := ((hk_diff hv).hasDerivAt.const_mul c).div_const (2 * f u)
      rw [hnY_eq H G (Filter.eventuallyEq_of_mem (hJo.mem_nhds hv) fun _ ht ↦ hH _ hu _ ht),
        hnY_lin (β := fun s _ ↦ -(P s / (2 * f s))) hu hv ha.differentiableAt
          (differentiableAt_const _), ha.deriv, deriv_const, mul_zero]
    refine hPMC_conn.trans ⟨fun hpmc ↦ ?_, fun ⟨⟨_, hk₀⟩, hkf, ⟨c₀, hc₀⟩⟩ u hu v hv ↦ ?_⟩
    · obtain ⟨u₀, hu₀⟩ := hIn; obtain ⟨v₀, hv₀⟩ := hJn
      refine ⟨hJo.exists_is_const_of_deriv_eq_zero hJc.isPreconnected (fun _ hv ↦
        (hk_diff hv).differentiableWithinAt) fun v hv ↦ (by
          have h := ((hN_lin hu₀ hv).mp (hcY hu₀ hv ▸ (hpmc u₀ hu₀ v hv).2)).1
          simpa [hc0, (hf_pos u₀ hu₀).ne'] using h), fun u hu v hv ↦ mul_eq_zero.mpr (by
          have h := ((hN_lin hu hv).mp (hcX hu hv ▸ (hpmc u hu v hv).1)).1
          simpa [hc0, (hf_pos u hu).ne'] using h),
        (hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected (fun _ hu ↦
          (hbu hu).differentiableWithinAt) fun u hu ↦ ((hN_lin hu hv₀).mp
          (hcX hu hv₀ ▸ (hpmc u hu v₀ hv₀).1)).2).elim fun d₀ hd₀ ↦
          ⟨-d₀, fun u hu ↦ by linarith [hd₀ u hu]⟩⟩
    · rw [hcX hu hv, hcY hu hv, mul_assoc c, hkf u hu v hv, (Filter.eventuallyEq_of_mem
        (hJo.mem_nhds hv) hk₀).deriv_eq, (Filter.eventuallyEq_of_mem (hIo.mem_nhds hu) fun s hs ↦
          show -(P s / (2 * f s)) = -c₀ by rw [hc₀ s hs]).deriv_eq]; simp
  refine ⟨fun ⟨hpnm, hnot⟩ ↦ ?_, ?_⟩
  · obtain ⟨hnz', α, β, _, hnorm⟩ := hPNM_iff.mp hpnm
    have hnz u hu v hv := (hH_ne hu hv).mp (hnz' u hu v hv)
    obtain ⟨hβ0, hα0, hαβ⟩ := norm_coeffs_cases hIn hJn hc (fun u hu v hv ↦
      Real.sqrt_pos.mpr (normSum_pos_of_ne (hnz u hu v hv))) fun u hu v hv ↦
      normCoeff_eq_of_const_dir (hN_lin hu hv)
        (hH0' hu hv (normSum_pos_of_ne (hnz u hu v hv))) (hnorm u hu v hv)
    by_cases hβ : β = 0
    · exact Or.inl ⟨fun v hv hkv ↦ hIn.elim fun _ hu₀ ↦ (hnz _ hu₀ v hv).elim (· hkv)
        (· (hβ0 hβ _ hu₀)), hβ0 hβ⟩
    · by_cases hα : α = 0
      · exact Or.inr <| Or.inl ⟨hα0 hα, fun u hu hpu ↦ hJn.elim fun _ hv₀ ↦ (hnz u hu _ hv₀).elim
          (· (hα0 hα _ hv₀)) (· hpu), fun hc₀ ↦ hnot (hPMC_iff.mpr ⟨⟨0, hα0 hα⟩, fun _ _ v hv ↦ by
          simp [hα0 hα v hv], hc₀⟩)⟩
      · obtain ⟨u₀, hu₀, v₀, hv₀, hk₀, hc₁, hk_eq, hP_eq⟩ := hαβ hα hβ
        refine Or.inr <| Or.inr ⟨k v₀, P u₀, hk₀, hc₁, hk_eq, by_contra fun hn ↦ ?_, hP_eq⟩
        push Not at hn; obtain ⟨r₀, hr₀⟩ := hIo.exists_is_const_of_deriv_eq_zero
          hIc.isPreconnected (fun _ hu ↦ (hf_diff hu).differentiableWithinAt) hn
        exact hnot (hPMC_iff.mpr ⟨⟨k v₀, hk_eq⟩, fun u hu _ _ ↦ by simp [hn u hu],
          ⟨P u₀ / (2 * r₀), fun u hu ↦ by rw [hP_eq u hu, hr₀ u hu]⟩⟩)
  · rintro (⟨hk_ne, hP0⟩ | ⟨hk0, hP_ne, hnot_c⟩ | ⟨k₀, c₁, hk₀, _, hk_eq, hdf_ne, hP_eq⟩)
    · obtain ⟨s, hs, hq⟩ :=
        sq_norm_unit_sign hJc (fun _ hv ↦ (hk_diff hv).continuousAt.continuousWithinAt) hk_ne
      obtain ⟨u₁, hu₁, hdf₁⟩ := hP0_fne hP0; obtain ⟨v₀, hv₀⟩ := hJn
      exact ⟨hPNM_iff.mpr ⟨fun _ hu _ hv ↦ (hH_ne hu hv).mpr (Or.inl (hk_ne _ hv)), c * s, 0,
        (by rcases hc with rfl | rfl <;> simp [hs]), fun u hu v hv ↦ (hH0' hu hv
          (normSum_pos_of_ne (Or.inl (hk_ne v hv)))).trans
          (by simp [hP0 u hu, mul_div_assoc, hq v hv])⟩,
        fun h ↦ (mul_eq_zero.mp ((hPMC_iff.mp h).2.1 u₁ hu₁ v₀ hv₀)).elim (hk_ne v₀ hv₀) hdf₁⟩
    · obtain ⟨s, hs, hq⟩ :=
        sq_norm_unit_sign hIc (fun _ hu ↦ (hP_diff hu).continuousAt.continuousWithinAt) hP_ne
      exact ⟨hPNM_iff.mpr ⟨fun _ hu _ hv ↦ (hH_ne hu hv).mpr (Or.inr (hP_ne _ hu)), 0, -s,
        by simp [hs], fun u hu v hv ↦ (hH0' hu hv (normSum_pos_of_ne (Or.inr
          (hP_ne u hu)))).trans (by simp [hk0 v hv, hq u hu])⟩, fun h ↦ hnot_c (hPMC_iff.mp h).2.2⟩
    · obtain ⟨u₁, hu₁, hdf₁⟩ := hdf_ne; obtain ⟨v₀, hv₀⟩ := hJn
      exact ⟨hPNM_iff.mpr ⟨fun _ hu _ hv ↦ (hH_ne hu hv).mpr (Or.inl (hk_eq _ hv ▸ hk₀)),
        c * k₀ / Real.sqrt (k₀ ^ 2 + c₁ ^ 2), -(c₁ / Real.sqrt (k₀ ^ 2 + c₁ ^ 2)),
        unit_norm_coeffs_sq hc (normSum_pos_of_ne (Or.inl hk₀)), fun u hu v hv ↦ by
          rw [hH0' hu hv (normSum_pos_of_ne (Or.inl (hk_eq v hv ▸ hk₀))), hk_eq v hv, hP_eq u hu]⟩,
        fun h ↦ (mul_eq_zero.mp (hk_eq v₀ hv₀ ▸ (hPMC_iff.mp h).2.1 u₁ hu₁ v₀ hv₀)).elim hk₀ hdf₁⟩
end GenSurface

private lemma firstKind_curvature_term_const_of_f_mul_dg_eq (S : FirstKindMeridianSurface)
    {c₁ d₀ : ℝ} (hne : ∃ u₁ ∈ S.I, deriv S.f u₁ ≠ 0)
    (hfg : ∀ u ∈ S.I, S.f u * deriv S.g u = d₀ + c₁ * S.f u) :
    ∀ u ∈ S.I, S.f u * S.kappaM u + deriv S.g u = c₁ := by
  let P u := S.f u * S.kappaM u + deriv S.g u; let U₁ := {u ∈ S.I | deriv S.f u ≠ 0}
  have hP_cont : ∀ u ∈ S.I, ContinuousAt P u := fun u hu ↦ (((S.differentiableAt_f hu).mul
    (S.differentiableAt_kappaM hu)).add (S.differentiableAt_deriv_g hu)).continuousAt
  have hP_cl : ∀ u ∈ S.I, u ∈ closure U₁ → P u = c₁ := fun u hu hcl ↦ const_of_cont_on_closure
    (hP_cont u hu) hcl fun w ⟨hw, hdf⟩ ↦ mul_left_cancel₀ hdf <| by
      linear_combination (S.hasDerivAt_f_mul_deriv_g hw).unique ((((S.differentiableAt_f
        hw).hasDerivAt.const_mul c₁).const_add d₀).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hw) hfg))
  have hbridge : ∀ {a b : ℝ}, a < b → Icc a b ⊆ S.I → (∀ x ∈ Ioo a b, deriv S.f x = 0) →
      P a = P b := fun {a b} hab hsub hz ↦ by
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ x ∈ Ioo a b, deriv S.g x = σ := (eq_or_eq_neg_of_sq_one
      (convex_Ioo a b) (S.continuousOn_deriv_g.mono (Ioo_subset_Icc_self.trans hsub)) fun x hx ↦
        by have hsp := S.unitSpeed_meridian x (hsub (Ioo_subset_Icc_self hx))
           rw [hz x hx] at hsp; linarith).elim (⟨1, ·⟩) (⟨-1, ·⟩)
    have hP_Ioo : ∀ x ∈ Ioo a b, P x = σ := fun x hx ↦ by
      dsimp [P]; rw [FirstKindMeridianSurface.kappaM_def, hz x hx, (Filter.eventuallyEq_of_mem
        (isOpen_Ioo.mem_nhds hx) hz).deriv_eq, deriv_const, hσ x hx]; ring
    let endpt p (hp : p ∈ Icc a b) := const_of_cont_on_closure
      (hP_cont p (hsub hp)) (closure_Ioo hab.ne ▸ hp) hP_Ioo
    exact (endpt a (left_mem_Icc.mpr hab.le)).trans (endpt b (right_mem_Icc.mpr hab.le)).symm
  intro u hu; by_cases hcl : u ∈ closure U₁; · exact hP_cl u hu hcl
  obtain ⟨u₁, hu₁, hdf₁⟩ := hne; have hu₁_cl : u₁ ∈ closure U₁ := subset_closure ⟨hu₁, hdf₁⟩
  have hord := convex_iff_ordConnected.mp S.convex_I
  rcases lt_or_gt_of_ne (fun heq : u = u₁ ↦ hcl (heq ▸ hu₁_cl)) with hlt | hgt
  · have hBb : BddBelow (Icc u u₁ ∩ closure U₁) := ⟨u, fun _ hx ↦ hx.1.1⟩
    have hp := (isClosed_Icc.inter isClosed_closure).csInf_mem ⟨u₁, right_mem_Icc.mpr hlt.le,
      hu₁_cl⟩ hBb; have hsub := (Icc_subset_Icc_right hp.1.2).trans (hord.out hu hu₁)
    exact (hbridge (lt_of_le_of_ne hp.1.1 fun h ↦ hcl (h ▸ hp.2)) hsub fun x hx ↦ by_contra fun
      hnz ↦ by linarith [hx.2, csInf_le hBb ⟨⟨hx.1.le, hx.2.le.trans hp.1.2⟩, subset_closure
        ⟨hsub (Ioo_subset_Icc_self hx), hnz⟩⟩]).trans (hP_cl _ (hord.out hu hu₁ hp.1) hp.2)
  · have hAb : BddAbove (Icc u₁ u ∩ closure U₁) := ⟨u, fun _ hx ↦ hx.1.2⟩
    have hp := (isClosed_Icc.inter isClosed_closure).csSup_mem ⟨u₁, left_mem_Icc.mpr hgt.le,
      hu₁_cl⟩ hAb; have hsub := (Icc_subset_Icc_left hp.1.1).trans (hord.out hu₁ hu)
    exact (hbridge (lt_of_le_of_ne hp.1.2 fun h ↦ hcl (h ▸ hp.2)) hsub fun x hx ↦ by_contra fun
      hnz ↦ by linarith [hx.1, le_csSup hAb ⟨⟨hp.1.1.trans hx.1.le, hx.2.le⟩, subset_closure
        ⟨hsub (Ioo_subset_Icc_self hx), hnz⟩⟩]).symm.trans (hP_cl _ (hord.out hu₁ hu hp.1) hp.2)
private lemma f_mul_dg_eq_of_curvature_term_const {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    {f g kappaM : ℝ → ℝ} (hf : ∀ {u}, u ∈ I → DifferentiableAt ℝ f u) (hfg : ∀ {u}, u ∈ I →
      HasDerivAt (fun s ↦ f s * deriv g s) (deriv f u * (f u * kappaM u + deriv g u)) u)
    {c₁ : ℝ} (hP : ∀ u ∈ I, f u * kappaM u + deriv g u = c₁) :
    ∃ d₀ : ℝ, ∀ u ∈ I, f u * deriv g u = d₀ + c₁ * f u :=
  let hφ u (hu : u ∈ I) : HasDerivAt (fun s ↦ f s * deriv g s - c₁ * f s) 0 u :=
    ((hfg hu).fun_sub ((hf hu).hasDerivAt.const_mul c₁)).congr_deriv (by rw [hP u hu]; ring)
  (hIo.exists_is_const_of_deriv_eq_zero hIc.isPreconnected (fun u hu ↦ (hφ u
    hu).differentiableAt.differentiableWithinAt) fun u hu ↦ (hφ u hu).deriv).imp
    fun _ hd₀ u hu ↦ by linarith [hd₀ u hu]
private lemma sqrt_quad_deriv_ne_zero {I : Set ℝ} (hIo : IsOpen I) (hIn : I.Nonempty) {f : ℝ → ℝ}
    {a b : ℝ} (hf : ∀ u ∈ I, 0 < u ^ 2 + 2 * a * u + b ∧ f u = Real.sqrt (u ^ 2 + 2 * a * u + b)) :
    ∃ u₁ ∈ I, deriv f u₁ ≠ 0 := by
  obtain ⟨u₀, hu₀⟩ := hIn; obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hIo u₀ hu₀
  obtain ⟨u₁, hu₁, hne⟩ : ∃ u₁ ∈ I, u₁ + a ≠ 0 := if h : u₀ = -a then ⟨u₀ + r / 2, hsub <| by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith,
    by linarith⟩ else ⟨u₀, hu₀, fun h0 ↦ h (by linarith)⟩
  have hp : HasDerivAt (fun s ↦ s ^ 2 + 2 * a * s + b) (2 * (u₁ + a)) u₁ := (((hasDerivAt_pow 2
    u₁).fun_add ((hasDerivAt_id u₁).const_mul (2 * a))).add_const b).congr_deriv (by ring)
  exact ⟨u₁, hu₁, ((Filter.eventuallyEq_of_mem (hIo.mem_nhds hu₁) fun s hs ↦
    (hf s hs).2).deriv_eq.trans (hp.sqrt (hf u₁ hu₁).1.ne').deriv).symm ▸
    div_ne_zero (mul_ne_zero two_ne_zero hne)
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hf u₁ hu₁).1).ne')⟩
private lemma integral_analytic_contDiffOn {I D : Set ℝ} (hIo : IsOpen I) (hI_sub : I ⊆ D)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ D) (hφ_an : ∀ u₀ ∈ I, AnalyticAt ℝ φ u₀)
    {a c : ℝ} (haD : a ∈ D) (hDc : Convex ℝ D) :
    ContDiffOn ℝ ⊤ (fun t ↦ c + ∫ s in a..t, φ s) I := (hIo.contDiffOn_iff).mpr fun u₀ hu₀ ↦ by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • .id ℝ ℝ
  have hL : ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → ‖L t‖ ≤ 1 := Filter.Eventually.of_forall fun t ht ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [uIoc_of_le zero_le_one] at ht; simpa [L] using mul_le_of_le_one_left (norm_nonneg x)
        (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have htot_an : AnalyticAt ℝ (fun u ↦ (c + ∫ s in a..u₀, φ s) +
      (u - u₀) * ∫ t in (0 : ℝ)..1, φ (u₀ + t * (u - u₀))) u₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul <| by
      simpa [L, mul_sub] using (hφ_an u₀ hu₀).intervalIntegral_comp (L := L) (a := (0 : ℝ))
        (b := 1) (continuous_id.smul continuous_const).aestronglyMeasurable hL)
  refine htot_an.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hIo.mem_nhds hu₀)
    fun u hu ↦ ?_)
  have hord := convex_iff_ordConnected.mp hDc
  rw [add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
    ((hφ_cont.mono (hord.uIcc_subset haD (hI_sub hu₀))).intervalIntegrable)
    ((hφ_cont.mono (hord.uIcc_subset (hI_sub hu₀) (hI_sub hu))).intervalIntegrable)]
  congr 2; by_cases huu₀ : u = u₀; · subst huu₀; simp
  have hne := sub_ne_zero.mpr huu₀
  rw [show (fun x ↦ φ (u₀ + x * (u - u₀))) = fun x ↦ φ (u₀ + (u - u₀) * x) by ext; ring_nf,
    intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := 1) φ hne u₀,
    mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul, mul_inv_cancel_left₀ hne]
end PrivateHelpers

/-! ### 2. Normalized Mean Curvature Direction and Covariant Derivatives -/

section NormMeanCurvatureDirection
private lemma firstKind_normSum_pos (S : FirstKindMeridianSurface) {u v : ℝ} (hu : u ∈ S.I)
    (hv : v ∈ S.J) (h : S.meanCurvVec u v ≠ 0) :
    0 < S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2 :=
  normSum_pos_of_ne <| not_and_or.mp fun h0 ↦ h ((S.meanCurvVec_eq_zero_iff hu hv).mpr h0)
private lemma secondKind_normSum_pos (S : SecondKindMeridianSurface) {u v : ℝ} (hu : u ∈ S.I)
    (hv : v ∈ S.J) (h : S.meanCurvVec u v ≠ 0) :
    0 < S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2 :=
  normSum_pos_of_ne <| not_and_or.mp fun h0 ↦ h ((S.meanCurvVec_eq_zero_iff hu hv).mpr h0)
private lemma firstKind_diff_P (S : FirstKindMeridianSurface) {u : ℝ} (hu : u ∈ S.I) :
    DifferentiableAt ℝ (fun s ↦ S.f s * S.kappaM s + deriv S.g s) u :=
  ((S.differentiableAt_f hu).fun_mul (S.differentiableAt_kappaM hu)).fun_add
    (S.differentiableAt_deriv_g hu)
private lemma secondKind_diff_P (S : SecondKindMeridianSurface) {u : ℝ} (hu : u ∈ S.I) :
    DifferentiableAt ℝ (fun s ↦ S.f s * S.kappaM s + deriv S.g s) u :=
  ((S.differentiableAt_f hu).fun_mul (S.differentiableAt_kappaM hu)).fun_add
    (S.differentiableAt_deriv_g hu)

/-- Explicit adapted-frame expansion of `H₀` for a non-minimal `FirstKindMeridianSurface`. -/
theorem firstKind_normMeanCurvVec_eq (S : FirstKindMeridianSurface) {u v : ℝ} (hu : u ∈ S.I)
    (hv : v ∈ S.J) (hH : S.meanCurvVec u v ≠ 0) : S.normMeanCurvVec u v =
      (-(S.kappa v / Real.sqrt (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2))) •
        S.frameN1 u v +
      (-((S.f u * S.kappaM u + deriv S.g u) /
        Real.sqrt (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2))) • S.frameN2 u v := by
  rw [FirstKindMeridianSurface.normMeanCurvVec_def, S.meanCurvNorm_eq hu hv, S.meanCurvVec_eq hu hv]
  ext; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr (firstKind_normSum_pos S hu hv hH)).ne', S.f_ne_zero hu]; ring

/-- Normal covariant derivative `D_X H₀` for `FirstKindMeridianSurface`. -/
theorem firstKind_normConnX_normMeanCurvVec (S : FirstKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnX S.normMeanCurvVec u v =
      deriv (fun s ↦ -(S.kappa v / Real.sqrt (S.kappa v ^ 2 +
        (S.f s * S.kappaM s + deriv S.g s) ^ 2))) u • S.frameN1 u v +
      deriv (fun s ↦ -((S.f s * S.kappaM s + deriv S.g s) / Real.sqrt (S.kappa v ^ 2 +
        (S.f s * S.kappaM s + deriv S.g s) ^ 2))) u • S.frameN2 u v := by
  simpa [neg_one_mul, neg_div] using normConnX_H0_gen (c := -1) S.isOpen_I
    firstKind_normConnX_congr S.normConnX_linear S.differentiableAt_kappa (firstKind_diff_P S)
    (fun s hs t ht ↦ firstKind_normSum_pos S hs ht (hnz s hs t ht)) (fun s hs t ht ↦ by
      rw [firstKind_normMeanCurvVec_eq S hs ht (hnz s hs t ht), neg_one_mul, neg_div]) hu hv

/-- Normal covariant derivative `D_Y H₀` for `FirstKindMeridianSurface`. -/
theorem firstKind_normConnY_normMeanCurvVec (S : FirstKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.normMeanCurvVec u v =
      ((S.f u)⁻¹ * deriv (fun t ↦ -(S.kappa t / Real.sqrt (S.kappa t ^ 2 +
        (S.f u * S.kappaM u + deriv S.g u) ^ 2))) v) • S.frameN1 u v +
      ((S.f u)⁻¹ * deriv (fun t ↦ -((S.f u * S.kappaM u + deriv S.g u) / Real.sqrt (S.kappa t ^ 2 +
        (S.f u * S.kappaM u + deriv S.g u) ^ 2))) v) • S.frameN2 u v := by
  simpa [neg_one_mul, neg_div] using normConnY_H0_gen (c := -1) S.isOpen_J
    firstKind_normConnY_congr S.normConnY_linear S.differentiableAt_kappa (firstKind_diff_P S)
    (fun s hs t ht ↦ firstKind_normSum_pos S hs ht (hnz s hs t ht)) (fun s hs t ht ↦ by
      rw [firstKind_normMeanCurvVec_eq S hs ht (hnz s hs t ht), neg_one_mul, neg_div]) hu hv

/-- Constant normal direction characterization for `FirstKindMeridianSurface`. -/
theorem firstKind_hasParallelNormMeanCurv_iff (S : FirstKindMeridianSurface) :
    S.HasParallelNormMeanCurv ↔ (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧
        ∀ u ∈ S.I, ∀ v ∈ S.J, S.normMeanCurvVec u v = α • S.frameN1 u v + β • S.frameN2 u v := by
  rw [FirstKindMeridianSurface.hasParallelNormMeanCurv_iff]; refine hasParallelNormMeanCurv_iff_gen
    S.isOpen_I S.isOpen_J S.pos_f firstKind_normConnX_congr firstKind_normConnY_congr
    S.normConnX_linear S.normConnY_linear S.frameN_linear_eq_zero_iff S.convex_I S.nonempty_I
    S.convex_J S.nonempty_J (c := -1) (Or.inr rfl) S.differentiableAt_kappa (firstKind_diff_P S)
    (fun u hu v hv hp ↦ by
      rw [firstKind_normMeanCurvVec_eq S hu hv (not_imp_not.mpr (S.meanCurvVec_eq_zero_iff hu hv).mp
        fun ⟨hk, hP⟩ ↦ by rw [hk, hP] at hp; norm_num at hp), neg_one_mul, neg_div])
    fun hnz u hu v hv ↦ firstKind_normSum_pos S hu hv (hnz u hu v hv)

/-- Explicit adapted-frame expansion of `H₀` for a non-minimal `SecondKindMeridianSurface`. -/
theorem secondKind_normMeanCurvVec_eq (S : SecondKindMeridianSurface) {u v : ℝ} (hu : u ∈ S.I)
    (hv : v ∈ S.J) (hH : S.meanCurvVec u v ≠ 0) : S.normMeanCurvVec u v =
      (S.kappa v / Real.sqrt (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2)) •
        S.frameN1 u v +
      (-((S.f u * S.kappaM u + deriv S.g u) /
        Real.sqrt (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2))) • S.frameN2 u v := by
  rw [SecondKindMeridianSurface.normMeanCurvVec_def, S.meanCurvNorm_eq hu hv,
    S.meanCurvVec_eq hu hv]
  ext; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr (secondKind_normSum_pos S hu hv hH)).ne', S.f_ne_zero hu]; ring

/-- Normal covariant derivative `D_X H₀` for `SecondKindMeridianSurface`. -/
theorem secondKind_normConnX_normMeanCurvVec (S : SecondKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnX S.normMeanCurvVec u v =
      deriv (fun s ↦ S.kappa v / Real.sqrt (S.kappa v ^ 2 +
        (S.f s * S.kappaM s + deriv S.g s) ^ 2)) u • S.frameN1 u v +
      deriv (fun s ↦ -((S.f s * S.kappaM s + deriv S.g s) / Real.sqrt (S.kappa v ^ 2 +
        (S.f s * S.kappaM s + deriv S.g s) ^ 2))) u • S.frameN2 u v := by
  simpa using normConnX_H0_gen (c := 1) S.isOpen_I secondKind_normConnX_congr S.normConnX_linear
    S.differentiableAt_kappa (secondKind_diff_P S)
    (fun s hs t ht ↦ secondKind_normSum_pos S hs ht (hnz s hs t ht))
    (fun s hs t ht ↦ by rw [secondKind_normMeanCurvVec_eq S hs ht (hnz s hs t ht), one_mul]) hu hv

/-- Normal covariant derivative `D_Y H₀` for `SecondKindMeridianSurface`. -/
theorem secondKind_normConnY_normMeanCurvVec (S : SecondKindMeridianSurface)
    (hnz : ∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.normMeanCurvVec u v =
      ((S.f u)⁻¹ * deriv (fun t ↦ S.kappa t / Real.sqrt (S.kappa t ^ 2 +
        (S.f u * S.kappaM u + deriv S.g u) ^ 2)) v) • S.frameN1 u v +
      ((S.f u)⁻¹ * deriv (fun t ↦ -((S.f u * S.kappaM u + deriv S.g u) / Real.sqrt (S.kappa t ^ 2 +
        (S.f u * S.kappaM u + deriv S.g u) ^ 2))) v) • S.frameN2 u v := by
  simpa using normConnY_H0_gen (c := 1) S.isOpen_J secondKind_normConnY_congr S.normConnY_linear
    S.differentiableAt_kappa (secondKind_diff_P S)
    (fun s hs t ht ↦ secondKind_normSum_pos S hs ht (hnz s hs t ht))
    (fun s hs t ht ↦ by rw [secondKind_normMeanCurvVec_eq S hs ht (hnz s hs t ht), one_mul]) hu hv

/-- Constant normal direction characterization for `SecondKindMeridianSurface`. -/
theorem secondKind_hasParallelNormMeanCurv_iff (S : SecondKindMeridianSurface) :
    S.HasParallelNormMeanCurv ↔ (∀ u ∈ S.I, ∀ v ∈ S.J, S.meanCurvVec u v ≠ 0) ∧
      ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧
        ∀ u ∈ S.I, ∀ v ∈ S.J, S.normMeanCurvVec u v = α • S.frameN1 u v + β • S.frameN2 u v := by
  rw [SecondKindMeridianSurface.hasParallelNormMeanCurv_iff]; refine hasParallelNormMeanCurv_iff_gen
    S.isOpen_I S.isOpen_J S.pos_f secondKind_normConnX_congr secondKind_normConnY_congr
    S.normConnX_linear S.normConnY_linear S.frameN_linear_eq_zero_iff S.convex_I S.nonempty_I
    S.convex_J S.nonempty_J (c := 1) (Or.inl rfl) S.differentiableAt_kappa (secondKind_diff_P S)
    (fun u hu v hv hp ↦ by
      rw [secondKind_normMeanCurvVec_eq S hu hv (not_imp_not.mpr (S.meanCurvVec_eq_zero_iff hu
        hv).mp fun ⟨hk, hP⟩ ↦ by rw [hk, hP] at hp; norm_num at hp), one_mul])
    fun hnz u hu v hv ↦ secondKind_normSum_pos S hu hv (hnz u hu v hv)
end NormMeanCurvatureDirection

/-! ### 3. Repaired Classification Theorems 9.1 and 9.2 -/

section ClassificationTheorems
/-- **Theorem 9.1** (`\ref{Th:meridSurfParallelNorm}`, repaired): `M^I_m` satisfies `H ≠ 0`,
`DH₀ = 0`, and `DH ≠ 0` iff one of three cases holds: (i) `κ ≠ 0` and `(f, g)` solves the minimal
meridian ODE (`b - a² ≥ 0`); (ii) `κ ≡ 0`, `f κ_m + g' ≠ 0`, and `(f κ_m + g')/(2 f)` is
non-constant; (iii) `κ ≡ k₀ ≠ 0`, `f'` is not identically zero, and `f g' = d₀ + c₁ f` (`c₁ ≠ 0`).
-/
theorem firstKind_hasParallelNormMeanCurv_not_pmc_iff (S : FirstKindMeridianSurface) :
    S.HasParallelNormMeanCurv ∧ ¬ S.HasParallelMeanCurv ↔
      ((∀ v ∈ S.J, S.kappa v ≠ 0) ∧ ∃ a b c sg : ℝ, 0 ≤ b - a ^ 2 ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧ S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
          (if b - a ^ 2 = 0 then S.g u = c else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
            S.g u = sg * Real.sqrt (b - a ^ 2) *
              Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c)) ∨
      ((∀ v ∈ S.J, S.kappa v = 0) ∧ (∀ u ∈ S.I, S.f u * S.kappaM u + deriv S.g u ≠ 0) ∧
        ¬ ∃ c₀ : ℝ, ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u) = c₀) ∨
      (∃ k₀ c₁ d₀ : ℝ, k₀ ≠ 0 ∧ c₁ ≠ 0 ∧ (∀ v ∈ S.J, S.kappa v = k₀) ∧
        (∃ u ∈ S.I, deriv S.f u ≠ 0) ∧ ∀ u ∈ S.I, S.f u * deriv S.g u = d₀ + c₁ * S.f u) := by
  rw [pnm_not_pmc_of_gen S.isOpen_I S.isOpen_J S.pos_f firstKind_normConnX_congr
    firstKind_normConnY_congr S.normConnX_linear S.normConnY_linear S.frameN_linear_eq_zero_iff
    S.convex_I S.nonempty_I S.convex_J S.nonempty_J S.HasParallelNormMeanCurv S.HasParallelMeanCurv
    (c := -1) (Or.inr rfl) S.differentiableAt_f S.differentiableAt_kappa (firstKind_diff_P S)
    (fun u hu v hv ↦ by rw [S.meanCurvVec_eq hu hv]; ext; simp [smul_eq_mul]; ring)
    (fun hu hv h ↦ by simpa [neg_one_mul, neg_div] using firstKind_normMeanCurvVec_eq S hu hv h)
    (firstKind_hasParallelNormMeanCurv_iff S) (FirstKindMeridianSurface.hasParallelMeanCurv_iff S)
    (fun hP0 ↦ by
      obtain ⟨_, _, _, _, _, _, hp⟩ := (firstKind_meridian_minimal_ode_iff S).mp
        ((firstKind_curvature_term_eq_zero_iff_ode S).mp hP0)
      exact sqrt_quad_deriv_ne_zero S.isOpen_I S.nonempty_I fun _ h ↦ ⟨(hp _ h).1, (hp _ h).2.1⟩)]
  exact ⟨Or.imp (fun ⟨hk, hP0⟩ ↦ ⟨hk, (firstKind_meridian_minimal_ode_iff S).mp
      ((firstKind_curvature_term_eq_zero_iff_ode S).mp hP0)⟩) (Or.imp id fun ⟨k₀, c₁, hk₀, hc₁, hk,
      hdf, hP⟩ ↦ (f_mul_dg_eq_of_curvature_term_const S.isOpen_I S.convex_I S.differentiableAt_f
      S.hasDerivAt_f_mul_deriv_g hP).elim fun d₀ hd₀ ↦ ⟨k₀, c₁, d₀, hk₀, hc₁, hk, hdf, hd₀⟩),
    Or.imp (fun ⟨hk, hode⟩ ↦ ⟨hk, (firstKind_curvature_term_eq_zero_iff_ode S).mpr
      ((firstKind_meridian_minimal_ode_iff S).mpr hode)⟩) (Or.imp id fun ⟨k₀, c₁, d₀, hk₀, hc₁, hk,
      hdf, hfg⟩ ↦ ⟨k₀, c₁, hk₀, hc₁, hk, hdf,
      firstKind_curvature_term_const_of_f_mul_dg_eq S hdf hfg⟩)⟩

/-- **Theorem 9.2** (`\ref{Th:meridSurfParallelNorm-2}`, repaired): `M^{II}_m` satisfies `H ≠ 0`,
`DH₀ = 0`, and `DH ≠ 0` iff one of three cases holds: (i) `κ ≠ 0` and `(f, g)` solves the minimal
meridian ODE (`a² - b ≥ 0`); (ii) `κ ≡ 0`, `f κ_m + g' ≠ 0`, and `(f κ_m + g')/(2 f)` is
non-constant; (iii) `κ ≡ k₀ ≠ 0` and `f g' = d₀ + c₁ f` (`c₁ ≠ 0`, with `f' ≠ 0` automatic). -/
theorem secondKind_hasParallelNormMeanCurv_not_pmc_iff (S : SecondKindMeridianSurface) :
    S.HasParallelNormMeanCurv ∧ ¬ S.HasParallelMeanCurv ↔
      ((∀ v ∈ S.J, S.kappa v ≠ 0) ∧ ∃ a b c sg : ℝ, 0 ≤ a ^ 2 - b ∧ (sg = 1 ∨ sg = -1) ∧
        ∀ u ∈ S.I, 0 < u ^ 2 + 2 * a * u + b ∧ S.f u = Real.sqrt (u ^ 2 + 2 * a * u + b) ∧
          (if a ^ 2 - b = 0 then S.g u = c else u + a + Real.sqrt (u ^ 2 + 2 * a * u + b) ≠ 0 ∧
            S.g u = sg * Real.sqrt (a ^ 2 - b) *
              Real.log |u + a + Real.sqrt (u ^ 2 + 2 * a * u + b)| + c)) ∨
      ((∀ v ∈ S.J, S.kappa v = 0) ∧ (∀ u ∈ S.I, S.f u * S.kappaM u + deriv S.g u ≠ 0) ∧
        ¬ ∃ c₀ : ℝ, ∀ u ∈ S.I, (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u) = c₀) ∨
      (∃ k₀ c₁ d₀ : ℝ, k₀ ≠ 0 ∧ c₁ ≠ 0 ∧
        (∀ v ∈ S.J, S.kappa v = k₀) ∧ ∀ u ∈ S.I, S.f u * deriv S.g u = d₀ + c₁ * S.f u) := by
  rw [pnm_not_pmc_of_gen S.isOpen_I S.isOpen_J S.pos_f secondKind_normConnX_congr
    secondKind_normConnY_congr S.normConnX_linear S.normConnY_linear S.frameN_linear_eq_zero_iff
    S.convex_I S.nonempty_I S.convex_J S.nonempty_J S.HasParallelNormMeanCurv S.HasParallelMeanCurv
    (c := 1) (Or.inl rfl) S.differentiableAt_f S.differentiableAt_kappa (secondKind_diff_P S)
    (fun u hu v hv ↦ by rw [S.meanCurvVec_eq hu hv]; ext; simp [smul_eq_mul]; ring)
    (fun hu hv h ↦ by simpa [one_mul] using secondKind_normMeanCurvVec_eq S hu hv h)
    (secondKind_hasParallelNormMeanCurv_iff S) (SecondKindMeridianSurface.hasParallelMeanCurv_iff S)
    fun _ ↦ S.nonempty_I.elim fun u₀ hu₀ ↦ ⟨u₀, hu₀, S.deriv_f_ne_zero hu₀⟩]
  exact ⟨Or.imp (fun ⟨hk, hP0⟩ ↦ ⟨hk, (secondKind_meridian_minimal_ode_iff S).mp
      ((secondKind_curvature_term_eq_zero_iff_ode S).mp hP0)⟩) (Or.imp id fun ⟨k₀, c₁, hk₀, hc₁, hk,
      _, hP⟩ ↦ (f_mul_dg_eq_of_curvature_term_const S.isOpen_I S.convex_I S.differentiableAt_f
      S.hasDerivAt_f_mul_deriv_g hP).elim fun d₀ hd₀ ↦ ⟨k₀, c₁, d₀, hk₀, hc₁, hk, hd₀⟩),
    Or.imp (fun ⟨hk, hode⟩ ↦ ⟨hk, (secondKind_curvature_term_eq_zero_iff_ode S).mpr
      ((secondKind_meridian_minimal_ode_iff S).mpr hode)⟩) (Or.imp id fun ⟨k₀, c₁, d₀, hk₀, hc₁, hk,
      hfg⟩ ↦ S.nonempty_I.elim fun u₀ hu₀ ↦ ⟨k₀, c₁, hk₀, hc₁, hk, ⟨u₀, hu₀, S.deriv_f_ne_zero hu₀⟩,
      fun u hu ↦ mul_left_cancel₀ (S.deriv_f_ne_zero hu) (by
        linear_combination (S.hasDerivAt_f_mul_deriv_g hu).unique ((((S.differentiableAt_f
          hu).hasDerivAt.const_mul c₁).const_add d₀).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) hfg)))⟩)⟩
end ClassificationTheorems

/-! ### 4. Errata Counterexamples and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses
/-- Summary of Section 9 errata witnesses already verified on linear meridian profiles:
zero-discriminant planar boundaries (`b - a² = 0`, `a² - b = 0`), omitted `κ ≡ 0` families,
equal-square `c₁² = κ²` witnesses, and unit-speed failure of paper Theorem 9.1(ii). -/
theorem thm91_thm92_errata_witnesses :
    (firstKindPNMZeroDiscWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMZeroDiscWitness.HasParallelMeanCurv) ∧
    (secondKindPNMZeroDiscWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMZeroDiscWitness.HasParallelMeanCurv) ∧
    (firstKindPNMKappaZeroWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMKappaZeroWitness.HasParallelMeanCurv) ∧
    (secondKindPNMKappaZeroWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMKappaZeroWitness.HasParallelMeanCurv) ∧
    (firstKindPNMEqualSqWitness.HasParallelNormMeanCurv ∧
      ¬ firstKindPNMEqualSqWitness.HasParallelMeanCurv) ∧
    (secondKindPNMEqualSqWitness.HasParallelNormMeanCurv ∧
      ¬ secondKindPNMEqualSqWitness.HasParallelMeanCurv) ∧
    (deriv (fun t : ℝ ↦ Real.sqrt (1 - (t - 1 / 2) ^ 2) * (2 * t - 1 / 2) / 4 +
        (1 / 2 : ℝ) * Real.arcsin (t - 1 / 2)) 1 ^ 2 +
      deriv (fun t : ℝ ↦ t ^ 2 / 2 - (1 / 2 : ℝ) * t) 1 ^ 2 ≠ 1) :=
  ⟨firstKindPNMZeroDiscWitness_props, secondKindPNMZeroDiscWitness_props,
    firstKindPNMKappaZeroWitness_props, secondKindPNMKappaZeroWitness_props,
    firstKindPNMEqualSqWitness_props, secondKindPNMEqualSqWitness_props,
    thm91_paper_case2_not_unitSpeed⟩

private lemma curvature_term_const_of_pnm_const_kappa {I J : Set ℝ} {v₀ : ℝ} (hv₀ : v₀ ∈ J)
    (P : ℝ → ℝ) {N1 N2 H0 : ℝ → ℝ → Fin 4 → ℝ} {c k₀ : ℝ} (hc : c = 1 ∨ c = -1) (hk₀ : k₀ ≠ 0)
    (hH0 : ∀ u ∈ I, H0 u v₀ = (c * k₀ / Real.sqrt (k₀ ^ 2 + P u ^ 2)) • N1 u v₀ +
      (-(P u / Real.sqrt (k₀ ^ 2 + P u ^ 2))) • N2 u v₀) (hN_lin : ∀ {u : ℝ}, u ∈ I →
        ∀ {c₁ c₂ : ℝ}, c₁ • N1 u v₀ + c₂ • N2 u v₀ = 0 ↔ c₁ = 0 ∧ c₂ = 0)
    {α β : ℝ} (hnorm : ∀ u ∈ I, ∀ v ∈ J, H0 u v = α • N1 u v + β • N2 u v) :
    ∃ P₀ : ℝ, ∀ u ∈ I, P u = P₀ := ⟨-(c * k₀ * β / α), fun u hu ↦ by
  let R := Real.sqrt (k₀ ^ 2 + P u ^ 2)
  have hD := (Real.sqrt_pos.mpr (normSum_pos_of_ne (p := P u) (Or.inl hk₀))).ne'
  have ⟨h1, h2⟩ := normCoeff_eq_of_const_dir (hN_lin hu) (hH0 u hu) (hnorm u hu v₀ hv₀)
  rw [← neg_div, eq_div_iff (fun h ↦ hk₀ (by rcases hc with rfl | rfl <;> simp_all)),
    (div_eq_iff hD).mp (by linarith : P u / R = -β)]
  linear_combination β * ((div_eq_iff hD).mp (by rwa [← mul_div_assoc] at h1) : c * k₀ = α * R)⟩
private noncomputable def correctedThm91Integrand (s : ℝ) : ℝ := Real.sqrt (1 - (s - 1 / 2) ^ 2)
private lemma correctedThm91_cont : Continuous correctedThm91Integrand :=
  continuous_sqrt.comp (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
private lemma correctedThm91_hd (t : ℝ) : HasDerivAt (fun x ↦ 1 + ∫ s in (0 : ℝ)..x,
    correctedThm91Integrand s) (correctedThm91Integrand t) t ∧
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - (1 / 2) * x) (t - 1 / 2) t :=
  ⟨(intervalIntegral.integral_hasDerivAt_right correctedThm91_cont.continuousOn.intervalIntegrable
    (correctedThm91_cont.stronglyMeasurableAtFilter _ _) correctedThm91_cont.continuousAt).const_add
    1, (((hasDerivAt_pow 2 t).div_const 2).fun_sub ((hasDerivAt_id' t).const_mul _)).congr_deriv
      (by ring)⟩

/-- Corrected unit-speed meridian surface corresponding to `a = 1, c = 1/2, κ ≡ 1` of paper
Theorem 9.1(ii): `f(t) = 1 + ∫ s in 0..t, √(1 - (s - 1/2)²)`, `g(t) = t² / 2 - t / 2`, `κ ≡ 1`. -/
noncomputable def firstKindThm91CorrectedWitness : FirstKindMeridianSurface :=
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < 1 - (s - 1 / 2) ^ 2 := fun _ hs ↦ by nlinarith [hs.1, hs.2]
  mkFirstKindOfConstSphere (Ioo 0 1) isOpen_Ioo (convex_Ioo 0 1) ⟨1 / 2, by norm_num⟩
    (fun t ↦ 1 + ∫ s in (0 : ℝ)..t, correctedThm91Integrand s) (fun t ↦ t ^ 2 / 2 - (1 / 2) * t)
    (integral_analytic_contDiffOn isOpen_Ioo (subset_univ _) correctedThm91_cont.continuousOn
      (fun u₀ hu₀ ↦ ((contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).pow 2)).sqrt
        (hpos u₀ hu₀).ne').analyticAt) (mem_univ 0) convex_univ)
    (((contDiff_id.pow 2).div_const 2).sub (contDiff_const.mul contDiff_id)).contDiffOn
    (fun t ht ↦ add_pos_of_pos_of_nonneg one_pos <|
      intervalIntegral.integral_nonneg ht.1.le fun _ _ ↦ Real.sqrt_nonneg _)
    (fun t ht ↦ by rw [(correctedThm91_hd t).1.deriv, (correctedThm91_hd t).2.deriv,
      correctedThm91Integrand, Real.sq_sqrt (hpos t ht).le]; ring) 1

theorem firstKindThm91CorrectedWitness_I : firstKindThm91CorrectedWitness.I = Ioo (0 : ℝ) 1 :=
  mkFirstKindOfConstSphere_I
theorem firstKindThm91CorrectedWitness_J : firstKindThm91CorrectedWitness.J = Set.univ :=
  mkFirstKindOfConstSphere_J
theorem firstKindThm91CorrectedWitness_f (t : ℝ) : firstKindThm91CorrectedWitness.f t =
    1 + ∫ s in (0 : ℝ)..t, Real.sqrt (1 - (s - 1 / 2) ^ 2) := congrFun mkFirstKindOfConstSphere_f t
theorem firstKindThm91CorrectedWitness_g (t : ℝ) :
    firstKindThm91CorrectedWitness.g t = t ^ 2 / 2 - (1 / 2 : ℝ) * t :=
  congrFun mkFirstKindOfConstSphere_g t
theorem firstKindThm91CorrectedWitness_kappa (v : ℝ) :
    firstKindThm91CorrectedWitness.kappa v = 1 := kappa_mkFirstKindOfConstSphere v

/-- Counterexample refuting the unit-speed corrected form of paper Theorem 9.1(ii):
`firstKindThm91CorrectedWitness` does NOT have parallel normalized mean curvature vector field
(`deriv (f κ_m + g') (1/2) = 2 ≠ 0`). -/
theorem firstKindThm91CorrectedWitness_not_pnm :
    ¬ firstKindThm91CorrectedWitness.HasParallelNormMeanCurv := by
  intro hpnm; let S := firstKindThm91CorrectedWitness
  have h12I : (1 / 2 : ℝ) ∈ S.I := firstKindThm91CorrectedWitness_I.symm ▸ by norm_num
  have h0J : (0 : ℝ) ∈ S.J := firstKindThm91CorrectedWitness_J.symm ▸ mem_univ 0
  obtain ⟨hnz, _, _, _, hnorm⟩ := (firstKind_hasParallelNormMeanCurv_iff S).mp hpnm
  obtain ⟨_, hP₀⟩ := curvature_term_const_of_pnm_const_kappa h0J
    (fun t ↦ S.f t * S.kappaM t + deriv S.g t) (c := -1) (k₀ := 1) (Or.inr rfl) one_ne_zero
    (fun u hu ↦ by rw [firstKind_normMeanCurvVec_eq S hu h0J (hnz u hu 0 h0J),
      firstKindThm91CorrectedWitness_kappa]; simp [neg_div])
    (fun hu _ _ ↦ S.frameN_linear_eq_zero_iff hu h0J) hnorm
  have hdf : deriv S.f = correctedThm91Integrand :=
    funext fun t ↦ (funext firstKindThm91CorrectedWitness_f) ▸ (correctedThm91_hd t).1.deriv
  have hd2f : HasDerivAt (deriv S.f) 0 (1 / 2) := hdf ▸ (((hasDerivAt_const _ 1).fun_sub
    (((hasDerivAt_id _).sub_const _).pow 2)).sqrt (by norm_num)).congr_deriv (by norm_num)
  have hdg : deriv S.g = fun t : ℝ ↦ t - 1 / 2 :=
    funext fun t ↦ (funext firstKindThm91CorrectedWitness_g) ▸ (correctedThm91_hd t).2.deriv
  have hdg_hd (t : ℝ) : HasDerivAt (deriv S.g) 1 t := hdg ▸ (hasDerivAt_id' t).sub_const (1 / 2)
  have hd2g : deriv (deriv S.g) = fun _ : ℝ ↦ 1 := funext fun t ↦ (hdg_hd t).deriv
  have hkm_hd : HasDerivAt S.kappaM 0 (1 / 2) := (funext S.kappaM_def ▸ ((hd2f.fun_mul
    (hd2g ▸ hasDerivAt_const (1 / 2) 1)).fun_sub ((hdg_hd (1 / 2)).fun_mul
      (S.differentiableAt_deriv_deriv_f h12I).hasDerivAt))).congr_deriv
    (by rw [hd2g, hdg, hd2f.deriv, hdf]; norm_num [correctedThm91Integrand])
  have hdP : deriv (fun t ↦ S.f t * S.kappaM t + deriv S.g t) (1 / 2) = 0 :=
    (Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds h12I) hP₀).deriv_eq.trans (deriv_const _ _)
  rw [(((S.differentiableAt_f h12I).hasDerivAt.fun_mul hkm_hd).fun_add (hdg_hd (1 / 2))).deriv,
    FirstKindMeridianSurface.kappaM_def, hd2g, hdg, hd2f.deriv, hdf] at hdP
  norm_num [correctedThm91Integrand] at hdP

private noncomputable def paperThm92Integrand (s : ℝ) : ℝ := Real.sqrt ((1 / s + 2) ^ 2 + 1)
private lemma paperThm92Integrand_contOn : ContinuousOn paperThm92Integrand (Ioi 0) :=
  ((((continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne').add
    continuousOn_const).pow 2).add continuousOn_const).sqrt
private lemma paperThm92Integrand_hasDerivAt {t : ℝ} (ht0 : 0 < t) : HasDerivAt
    (fun x ↦ 1 + ∫ s in (1 : ℝ)..x, paperThm92Integrand s) (paperThm92Integrand t) t :=
  (intervalIntegral.integral_hasDerivAt_right ((paperThm92Integrand_contOn.mono
    ((convex_iff_ordConnected.mp (convex_Ioi 0)).uIcc_subset one_pos ht0)).intervalIntegrable)
    (paperThm92Integrand_contOn.stronglyMeasurableAtFilter isOpen_Ioi t ht0)
    (paperThm92Integrand_contOn.continuousAt (isOpen_Ioi.mem_nhds ht0))).const_add 1

/-- Concrete `SecondKindMeridianSurface` realizing the exact formula of paper Theorem 9.2(ii) for
`a = 1`, `b = 0`, `c = 2`, `κ ≡ 1` (with `c² = 4 ≠ 1 = κ²`):
`f(t) = 1 + ∫ s in 1..t, √((1/s + 2)² + 1)` and `g(t) = log t + 2 t` on `(1, ∞)`. -/
noncomputable def secondKindThm92PaperCase2Witness : SecondKindMeridianSurface :=
  have hpos : ∀ s : ℝ, 0 < (1 / s + 2) ^ 2 + 1 := fun s ↦ by linarith [sq_nonneg (1 / s + 2)]
  mkSecondKindOfHorocycle (Ioi 1) isOpen_Ioi (convex_Ioi 1) ⟨2, mem_Ioi.mpr (by norm_num)⟩
    (fun t ↦ 1 + ∫ s in (1 : ℝ)..t, paperThm92Integrand s) (fun t ↦ Real.log t + 2 * t)
    (integral_analytic_contDiffOn isOpen_Ioi (fun _ ht ↦ lt_trans zero_lt_one (mem_Ioi.mp ht))
      paperThm92Integrand_contOn (fun u₀ hu₀ ↦ ((((contDiffAt_const.div contDiffAt_id
        (lt_trans zero_lt_one (mem_Ioi.mp hu₀)).ne').add contDiffAt_const).pow 2).add
        contDiffAt_const).sqrt (hpos u₀).ne' |>.analyticAt) (mem_Ioi.mpr one_pos) (convex_Ioi 0))
    ((contDiffOn_id.log fun _ ht ↦ (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne').add
      (contDiff_const.mul contDiff_id).contDiffOn)
    (fun t ht ↦ add_pos_of_pos_of_nonneg one_pos <| intervalIntegral.integral_nonneg
      (mem_Ioi.mp ht).le fun _ _ ↦ Real.sqrt_nonneg _)
    (fun t ht ↦ by
      have ht0 := lt_trans zero_lt_one (mem_Ioi.mp ht)
      rw [(paperThm92Integrand_hasDerivAt ht0).deriv, ((Real.hasDerivAt_log ht0.ne').fun_add
        ((hasDerivAt_id' t).const_mul 2)).deriv, paperThm92Integrand,
        Real.sq_sqrt (hpos t).le, one_div]; ring)

theorem secondKindThm92PaperCase2Witness_I : secondKindThm92PaperCase2Witness.I = Ioi (1 : ℝ) :=
  mkSecondKindOfHorocycle_I
theorem secondKindThm92PaperCase2Witness_J : secondKindThm92PaperCase2Witness.J = Set.univ :=
  mkSecondKindOfHorocycle_J
theorem secondKindThm92PaperCase2Witness_f (t : ℝ) : secondKindThm92PaperCase2Witness.f t =
    1 + ∫ s in (1 : ℝ)..t, Real.sqrt ((1 / s + 2) ^ 2 + 1) := congrFun mkSecondKindOfHorocycle_f t
theorem secondKindThm92PaperCase2Witness_g (t : ℝ) :
    secondKindThm92PaperCase2Witness.g t = Real.log t + 2 * t :=
  congrFun mkSecondKindOfHorocycle_g t
theorem secondKindThm92PaperCase2Witness_kappa (v : ℝ) :
    secondKindThm92PaperCase2Witness.kappa v = 1 := kappa_mkSecondKindOfHorocycle v

/-- Counterexample refuting paper Theorem 9.2(ii): `secondKindThm92PaperCase2Witness` satisfies
all hypotheses of paper Theorem 9.2(ii) (`a = 1, b = 0, c = 2, κ ≡ 1`, `c² = 4 ≠ 1`), yet
`¬ secondKindThm92PaperCase2Witness.HasParallelNormMeanCurv`. -/
theorem secondKindThm92PaperCase2Witness_not_pnm :
    ¬ secondKindThm92PaperCase2Witness.HasParallelNormMeanCurv := by
  intro hpnm; let S := secondKindThm92PaperCase2Witness
  have h0J : (0 : ℝ) ∈ S.J := secondKindThm92PaperCase2Witness_J.symm ▸ mem_univ 0
  obtain ⟨hnz, _, _, _, hnorm⟩ := (secondKind_hasParallelNormMeanCurv_iff S).mp hpnm
  obtain ⟨P₀, hP₀⟩ := curvature_term_const_of_pnm_const_kappa h0J
    (fun t ↦ S.f t * S.kappaM t + deriv S.g t) (c := 1) (k₀ := 1) (Or.inl rfl) one_ne_zero
    (fun u hu ↦ by rw [secondKind_normMeanCurvVec_eq S hu h0J (hnz u hu 0 h0J),
      secondKindThm92PaperCase2Witness_kappa]; simp)
    (fun hu _ _ ↦ S.frameN_linear_eq_zero_iff hu h0J) hnorm
  have ht_pos {t} (ht : t ∈ S.I) : (0 : ℝ) < t :=
    one_pos.trans (mem_Ioi.mp (secondKindThm92PaperCase2Witness_I ▸ ht))
  let R t := Real.sqrt (5 * t ^ 2 + 4 * t + 1)
  have hR_pos {t} (ht : t ∈ S.I) : 0 < 5 * t ^ 2 + 4 * t + 1 := by nlinarith [ht_pos ht]
  have hR0 {t} (ht : t ∈ S.I) : R t ≠ 0 := (Real.sqrt_pos.mpr (hR_pos ht)).ne'
  have hdf_eq t (ht : t ∈ S.I) : deriv S.f t = R t / t := by
    rw [show S.f = fun x ↦ 1 + ∫ s in (1 : ℝ)..x, paperThm92Integrand s from
      funext secondKindThm92PaperCase2Witness_f, (paperThm92Integrand_hasDerivAt (ht_pos ht)).deriv]
    rw [show paperThm92Integrand t = Real.sqrt ((5 * t ^ 2 + 4 * t + 1) / t ^ 2) by
        dsimp only [paperThm92Integrand]; congr 1; field_simp [(ht_pos ht).ne']; ring,
      Real.sqrt_div (hR_pos ht).le, Real.sqrt_sq (ht_pos ht).le]
  have hd_R t (ht : t ∈ S.I) : HasDerivAt R ((5 * t + 2) / R t) t := (((((hasDerivAt_pow 2
    t).const_mul 5).fun_add ((hasDerivAt_id' t).const_mul 4)).add_const 1).sqrt
      (hR_pos ht).ne').congr_deriv (by change _ / (2 * R t) = _; field_simp [hR0 ht]; ring)
  have hf_eq t (ht : t ∈ S.I) : S.f t = (1 + (2 - P₀) * t) * R t := by
    have hd2f : deriv (deriv S.f) t = -(2 * t + 1) / (t ^ 2 * R t) := by
      rw [(Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds ht) hdf_eq).deriv_eq,
        ((hd_R t ht).fun_div (hasDerivAt_id' t) (ht_pos ht).ne').deriv]
      field_simp [(ht_pos ht).ne', hR0 ht]; linear_combination -(Real.sq_sqrt (hR_pos ht).le)
    have hdg : deriv S.g t = (2 * t + 1) / t := (funext secondKindThm92PaperCase2Witness_g) ▸
      ((Real.hasDerivAt_log (ht_pos ht).ne').fun_add ((hasDerivAt_id' t).const_mul 2)).deriv.trans
        (by field_simp [(ht_pos ht).ne']; ring)
    have hterm := S.deriv_g_mul_curvature_term ht
    change deriv S.g t * (S.f t * S.kappaM t + deriv S.g t) = _ at hterm
    rw [hP₀ t ht, hdg, hd2f, hdf_eq t ht, div_pow, Real.sq_sqrt (hR_pos ht).le] at hterm
    have hc := congrArg (· * (t ^ 2 * R t)) hterm; field_simp [(ht_pos ht).ne', hR0 ht] at hc
    exact mul_left_cancel₀ (by linarith [ht_pos ht] : 2 * t + 1 ≠ 0) (by linear_combination hc)
  have hpoly t (ht : t ∈ S.I) : (2 - P₀) * (10 * t ^ 3 + 6 * t ^ 2 + t) = 2 * t + 1 := by
    have heq := (hdf_eq t ht).symm.trans <| ((Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds ht)
      hf_eq).deriv_eq).trans ((((((hasDerivAt_id' t).const_mul (2 - P₀)).const_add 1).congr_deriv
      (mul_one _)).fun_mul (hd_R t ht)).deriv)
    have hc := congrArg (· * (t * R t)) heq; field_simp [(ht_pos ht).ne', hR0 ht] at hc
    linear_combination -hc + (1 - (2 - P₀) * t) * Real.sq_sqrt (hR_pos ht).le
  have h2 := hpoly 2 (secondKindThm92PaperCase2Witness_I.symm ▸ by norm_num)
  have h3 := hpoly 3 (secondKindThm92PaperCase2Witness_I.symm ▸ by norm_num)
  norm_num at h2 h3; linarith

/-- Non-vacuity witness for Case (i) of `firstKind_hasParallelNormMeanCurv_not_pmc_iff`:
`f(u) = √(u² + 1)`, `g(u) = log(u + √(u² + 1))`, `κ ≡ 1` on `ℝ` (`a = 0, b = 1, b - a² = 1 > 0`). -/
noncomputable def firstKindPNMCase1Witness : FirstKindMeridianSurface :=
  let W := firstKindMinimalNonFlatWitness
  mkFirstKindOfConstSphere Set.univ isOpen_univ convex_univ ⟨0, mem_univ 0⟩ W.f W.g
    (firstKindMinimalNonFlatWitness_I ▸ W.smooth_f) (firstKindMinimalNonFlatWitness_I ▸ W.smooth_g)
    (fun u hu ↦ W.pos_f u (firstKindMinimalNonFlatWitness_I.symm ▸ hu))
    (fun u hu ↦ W.unitSpeed_meridian u (firstKindMinimalNonFlatWitness_I.symm ▸ hu)) 1

theorem firstKindPNMCase1Witness_I : firstKindPNMCase1Witness.I = Set.univ :=
  mkFirstKindOfConstSphere_I
theorem firstKindPNMCase1Witness_J : firstKindPNMCase1Witness.J = Set.univ :=
  mkFirstKindOfConstSphere_J
theorem firstKindPNMCase1Witness_f (u : ℝ) : firstKindPNMCase1Witness.f u =
    Real.sqrt (u ^ 2 + 2 * 0 * u + 1) :=
  (congrFun mkFirstKindOfConstSphere_f u).trans (firstKindMinimalNonFlatWitness_f u)
theorem firstKindPNMCase1Witness_g (u : ℝ) : firstKindPNMCase1Witness.g u =
    Real.log (u + 0 + Real.sqrt (u ^ 2 + 2 * 0 * u + 1)) :=
  (congrFun mkFirstKindOfConstSphere_g u).trans (firstKindMinimalNonFlatWitness_g u)
theorem firstKindPNMCase1Witness_kappa (v : ℝ) :
    firstKindPNMCase1Witness.kappa v = 1 := kappa_mkFirstKindOfConstSphere v

/-- `firstKindPNMCase1Witness` satisfies Case (i) of Theorem 9.1 (`HasParallelNormMeanCurv` and
`¬ HasParallelMeanCurv`). -/
theorem firstKindPNMCase1Witness_props : firstKindPNMCase1Witness.HasParallelNormMeanCurv ∧
    ¬ firstKindPNMCase1Witness.HasParallelMeanCurv := by
  rw [firstKind_hasParallelNormMeanCurv_not_pmc_iff]; left
  refine ⟨fun v _ ↦ by rw [firstKindPNMCase1Witness_kappa]; norm_num, 0, 1, 0, 1, by norm_num,
    Or.inl rfl, fun u _ ↦ ⟨by linarith [sq_nonneg u], firstKindPNMCase1Witness_f u, ?_⟩⟩
  have h2 : |u| < Real.sqrt (u ^ 2 + 2 * 0 * u + 1) :=
    (Real.sqrt_sq_eq_abs u).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  simp only [show (1 : ℝ) - 0 ^ 2 ≠ 0 by norm_num, ↓reduceIte]
  exact ⟨by linarith [neg_abs_le u], by rw [firstKindPNMCase1Witness_g u, Real.log_abs]; norm_num⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2605_29037
