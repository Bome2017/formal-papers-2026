module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02861.NCSpectralCurve
public import Papers.arxiv_2608_02861.TwoTraceGenus

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Planar, Genus-$g$, and Connected Two-Point Series and Path Functionals

This module bridges the GUE ribbon-graph genus moments (`GUEGenusMoments`, `TwoTraceGenus`)
with the formal non-commutative Laplace transform calculus (`NCLaplaceTransform`,
`PathConvolution`, `NCSpectralCurve`) under standard Lean axioms:

- Identification of the GUE planar moment generating series `planarMGF d` (`\label{eq:R-nc}`)
  with `nc2Series d` and `ncSpectralSeries d`, proof that `planarMGF d` solves the
  non-commutative spectral equation $W = 1 - W \cdot \Phi(W)$ (`\label{thm:nc-spectral}`),
  the directional resolvent `directionalResolvent d μ` ($R_\mu = \mathcal{L}_\mu(\mathcal{W})$),
  and the planar Wilson line `planarWilsonLine` solving Cass--Turner's equation (`\label{thm:CT}`).
- Exponential-growth moment generating series `genusMGF d g` and smooth Wilson-line
  corrections `genusWilsonLine d g` ($\mathcal{W}_g = \mathrm{ev}_\gamma(W_g)$) for all genera
  $g \ge 0$, together with continuity and initial values.
- Connected two-trace genus-$h$ source series `connSourceSeries d h` ($\Delta_h$) with proven
  exponential coefficient growth (`hasExpGrowth_connSourceSeries`) and the algebraic genus-$g$
  Schwinger--Dyson identity in `NCSeries d`.
- Planar connected two-point correlator `planarTwoPoint` ($\mathcal{W}_{0,2}(\gamma; a, b; c, e)$,
  `\label{eq:W02-signature-expansion}`), absolute summability, joint continuity in endpoints, and
  boundary vanishing.

## Main declarations

- `Papers.«arxiv-2608.02861».planarMGF`, `Papers.«arxiv-2608.02861».planarMGFExp`,
  `Papers.«arxiv-2608.02861».planarMGF_solves_ncSpectral`,
  `Papers.«arxiv-2608.02861».planarMGF_eq_nc2Series`,
  `Papers.«arxiv-2608.02861».directionalResolvent`,
  `Papers.«arxiv-2608.02861».planarWilsonLine`,
  `Papers.«arxiv-2608.02861».planarWilsonLineFunc`,
  `Papers.«arxiv-2608.02861».planarWilsonLine_solves_planar_eq`
- `Papers.«arxiv-2608.02861».genusMGF`, `Papers.«arxiv-2608.02861».genusMGFExp`,
  `Papers.«arxiv-2608.02861».genusWilsonLine`,
  `Papers.«arxiv-2608.02861».genusWilsonLineFunc`,
  `Papers.«arxiv-2608.02861».genusMGF_sd_ncSeries`
- `Papers.«arxiv-2608.02861».connSourceCoeff`,
  `Papers.«arxiv-2608.02861».connSourceSeries`,
  `Papers.«arxiv-2608.02861».connSourceSeriesExp`
- `Papers.«arxiv-2608.02861».planarTwoPoint`,
  `Papers.«arxiv-2608.02861».summable_norm_planarTwoPoint`,
  `Papers.«arxiv-2608.02861».continuous_planarTwoPoint`
-/

public section

open Equiv Filter Finset MeasureTheory TauCeti
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2608_02861

/-! ### Helper for `A * ncPhi B` Word Coefficients -/

section Helpers

variable {d : ℕ}

lemma mul_ncVar_append_singleton_wordCoeff (A B : NCSeries d) (I : List (Fin d))
    (μ : Fin d) :
    wordCoeff (A * ncVar μ * B) I =
      ∑ k : Fin I.length,
        if I.get k = μ then wordCoeff A (I.take k.1) * wordCoeff B (I.drop (k.1 + 1)) else 0 := by
  rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits, Fin.sum_univ_succ]
  have h0 : wordCoeff (A * ncVar μ) (I.take (0 : Fin (I.length + 1)).1) *
      wordCoeff B (I.drop (0 : Fin (I.length + 1)).1) = 0 := by
    rw [Fin.val_zero, List.take_zero, mul_wordCoeff, List.wordConv_nil]
    simp [ncVar_wordCoeff]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htake : I.take (k.succ : Fin (I.length + 1)).1 = I.take k.1 ++ [I.get k] := by
    rw [Fin.val_succ, List.take_succ_eq_append_getElem k.2]; rfl
  rw [htake]
  by_cases hk : I.get k = μ
  · subst hk; rw [mul_ncVar_append_coeff, ite_eq_left rfl]; simp
  · rw [ite_eq_right hk]
    have hcoeff : wordCoeff (A * ncVar μ) (I.take k.1 ++ [I.get k]) = 0 := by
      by_contra hnz
      obtain ⟨K, hK⟩ := eq_append_of_mul_ncVar_ne_zero hnz
      have hlast := congrArg List.getLast? hK
      simp only [List.getLast?_concat, Option.some.injEq] at hlast
      exact hk hlast
    rw [hcoeff, zero_mul]

lemma mul_ncPhi_append_singleton_wordCoeff (A B : NCSeries d) (I : List (Fin d))
    (μ : Fin d) :
    wordCoeff (A * ncPhi B) (I ++ [μ]) =
      ∑ k : Fin I.length,
        if I.get k = μ then wordCoeff A (I.take k.1) * wordCoeff B (I.drop (k.1 + 1)) else 0 := by
  rw [mul_ncPhi, finset_sum_wordCoeff]
  have hsum : (∑ ν : Fin d, wordCoeff ((A * ncVar ν) * (B * ncVar ν)) (I ++ [μ])) =
      wordCoeff (A * ncVar μ * B) I := by
    rw [Finset.sum_eq_single μ]
    · rw [← mul_assoc, mul_ncVar_append_coeff]
    · intro ν _ hν
      rw [← mul_assoc]
      by_contra hnz
      obtain ⟨K, hK⟩ := eq_append_of_mul_ncVar_ne_zero hnz
      have hlast := congrArg List.getLast? hK
      simp only [List.getLast?_concat, Option.some.injEq] at hlast
      exact hν hlast.symm
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  rw [hsum, mul_ncVar_append_singleton_wordCoeff]

lemma mul_ncPhi_nil_wordCoeff (A B : NCSeries d) :
    wordCoeff (A * ncPhi B) [] = 0 := by
  rw [mul_wordCoeff, List.wordConv_nil, ncPhi_wordCoeff_of_length_lt_two B (by simp), mul_zero]

end Helpers

/-! ### Planar Moment Generating Function and Directional Resolvent -/

section PlanarMGFAndWilsonLine

variable {d : ℕ}

/-- Planar moment generating function $W = \sum_I M_I\,\hat{x}_I$ (`\label{eq:R-nc}`) built
from the large-$N$ GUE planar moments `planarMoment d`. -/
noncomputable def planarMGF (d : ℕ) : NCSeries d :=
  ofWordCoeff (planarMoment d)

theorem planarMGF_def (d : ℕ) : planarMGF d = ofWordCoeff (planarMoment d) := by
  unfold planarMGF; rfl

@[simp]
theorem planarMGF_wordCoeff (I : List (Fin d)) :
    wordCoeff (planarMGF d) I = planarMoment d I := by
  rw [planarMGF_def, wordCoeff_ofWordCoeff]

/-- The GUE planar moment generating function `planarMGF d` solves the non-commutative spectral
equation $W = 1 - W \cdot \Phi(W)$ (`\label{thm:nc-spectral}`). -/
theorem planarMGF_solves_ncSpectral (d : ℕ) :
    planarMGF d = 1 - planarMGF d * ncPhi (planarMGF d) := by
  ext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [planarMGF_wordCoeff, planarMoment_nil, sub_wordCoeff, one_wordCoeff,
      mul_ncPhi_nil_wordCoeff]
    simp
  | append_singleton I μ _ =>
    rw [planarMGF_wordCoeff, sub_wordCoeff, one_wordCoeff,
      ite_eq_right (List.append_ne_nil_of_right_ne_nil I (List.cons_ne_nil μ [])),
      zero_sub, mul_ncPhi_append_singleton_wordCoeff, planarMoment_sd]
    simp only [planarMGF_wordCoeff]

/-- Coincidence of the GUE planar moment generating function `planarMGF d` with the noncrossing
pair-partition series `nc2Series d` (`\label{thm:nc2}`). -/
theorem planarMGF_eq_nc2Series (d : ℕ) : planarMGF d = nc2Series d :=
  ncSpectral_unique (planarMGF_solves_ncSpectral d) (nc2Series_solves_ncSpectral d)

/-- Coincidence of `planarMGF d` with the recursive series `ncSpectralSeries d`. -/
theorem planarMGF_eq_ncSpectralSeries (d : ℕ) : planarMGF d = ncSpectralSeries d :=
  ncSpectral_unique (planarMGF_solves_ncSpectral d) (ncSpectralSeries_solves d)

/-- Word-by-word identification $M_I = M_I^{\mathrm{NC}_2}$. -/
theorem planarMoment_eq_nc2Coeff (d : ℕ) (I : List (Fin d)) :
    planarMoment d I = nc2Coeff d I := by
  simpa using congrArg (fun Ω ↦ wordCoeff Ω I) (planarMGF_eq_nc2Series d)

/-- Exponential growth bound on `planarMGF d`. -/
theorem hasExpGrowth_planarMGF (d : ℕ) : HasExpGrowth (planarMGF d) :=
  ⟨1, zero_lt_one, 2, zero_lt_two, fun I ↦ by
    rw [planarMGF_wordCoeff, one_mul]
    exact norm_planarMoment_le d I⟩

/-- Planar moment generating function in `NCSeriesExp d`. -/
noncomputable def planarMGFExp (d : ℕ) : NCSeriesExp d :=
  ⟨planarMGF d, hasExpGrowth_planarMGF d⟩

theorem planarMGFExp_def (d : ℕ) :
    planarMGFExp d = ⟨planarMGF d, hasExpGrowth_planarMGF d⟩ := by
  unfold planarMGFExp; rfl

@[simp]
theorem planarMGFExp_coe (d : ℕ) : (planarMGFExp d : NCSeries d) = planarMGF d := by
  unfold planarMGFExp; rfl

theorem planarMGFExp_eq_nc2SeriesExp (d : ℕ) : planarMGFExp d = nc2SeriesExp d := by
  apply NCSeriesExp.ext
  rw [planarMGFExp_coe, nc2SeriesExp_coe, planarMGF_eq_nc2Series]

/-- Planar Wilson line $\mathcal{W}(\gamma; s, t) = \mathrm{ev}_\gamma(W)_{s,t} =
\sum_I M_I S^I_{s,t}(\gamma)$ on smooth paths (`\label{eq:wilson}`, `\label{eq:inverse}`). -/
noncomputable def planarWilsonLine (d : ℕ) (γ : SmoothPath d) (s t : ℝ) : ℂ :=
  evSeries (planarMGF d) γ.1 s t

theorem planarWilsonLine_def (d : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    planarWilsonLine d γ s t = evSeries (planarMGF d) γ.1 s t := by
  unfold planarWilsonLine; rfl

/-- Planar Wilson line packaged as a signature functional $\mathcal{W} \in \mathcal{S}$. -/
noncomputable def planarWilsonLineFunc (d : ℕ) : SigFunctional d :=
  evEquiv (planarMGFExp d)

theorem planarWilsonLineFunc_def (d : ℕ) :
    planarWilsonLineFunc d = evEquiv (planarMGFExp d) := by
  unfold planarWilsonLineFunc; rfl

@[simp]
theorem planarWilsonLineFunc_apply (d : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    planarWilsonLineFunc d γ s t = planarWilsonLine d γ s t := by
  rw [planarWilsonLineFunc_def, evEquiv_apply, planarMGFExp_coe, planarWilsonLine_def]

/-- Inversion identity $\mathcal{L}_B(\mathcal{W}) = W$ (`\label{eq:R-nc}`). -/
@[simp]
theorem bareLaplace_planarWilsonLineFunc (d : ℕ) :
    bareLaplace (planarWilsonLineFunc d) = planarMGFExp d := by
  rw [planarWilsonLineFunc_def, bareLaplace_evEquiv]

/-- $\mu$-directional non-commutative resolvent $R_\mu = \mathcal{L}_\mu(\mathcal{W}) =
W\,\hat{x}_\mu$ (`\label{eq:R-nc}`). -/
noncomputable def directionalResolvent (d : ℕ) (μ : Fin d) : NCSeriesExp d :=
  dirLaplace μ (planarWilsonLineFunc d)

theorem directionalResolvent_def (d : ℕ) (μ : Fin d) :
    directionalResolvent d μ = planarMGFExp d * ncVarExp μ := by
  rw [directionalResolvent, dirLaplace_def, bareLaplace_planarWilsonLineFunc]

/-- Word-pairing evaluation duality $\langle W, E_\gamma(s, t) \rangle =
\mathcal{W}(\gamma; s, t)$ (`\label{eq:pairing}`). -/
theorem wordPairing_planarMGF_sigSeries (γ : SmoothPath d) (s t : ℝ) :
    wordPairing (planarMGF d) (sigSeries γ.1 s t) = planarWilsonLine d γ s t :=
  wordPairing_sigSeries (planarMGF d) γ.1 s t

@[simp]
theorem planarWilsonLine_self (d : ℕ) (γ : SmoothPath d) (s : ℝ) :
    planarWilsonLine d γ s s = 1 := by
  rw [planarWilsonLine_def, evSeries_def, tsum_eq_single ([] : List (Fin d))]
  · simp [planarMGF_wordCoeff]
  · intro w hw; simp [pathSig_self, hw]

/-- Joint continuity of $(s, t) \mapsto \mathcal{W}(\gamma; s, t)$ for any smooth path `γ`. -/
theorem continuous_planarWilsonLine (d : ℕ) (γ : SmoothPath d) :
    Continuous (fun p : ℝ × ℝ ↦ planarWilsonLine d γ p.1 p.2) := by
  simpa only [← planarWilsonLineFunc_apply] using
    continuous_uncurry_sigFunctional (planarWilsonLineFunc d) γ

/-- **Planar path development equation (`\label{thm:CT}`, `\label{eq:CT}`)**:
$\mathcal{W}(\gamma; s, t) = 1 - (\mathcal{W} \star_\gamma \mathcal{W})(s, t)$ for $s \le t$. -/
theorem planarWilsonLine_solves_planar_eq (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    planarWilsonLine d γ s t =
      1 - pathConv (planarWilsonLine d) (planarWilsonLine d) γ s t := by
  have h := evSeries_nc2Series_solves_planar_eq γ hst
  have hconv : pathConv (planarWilsonLineFunc d) (planarWilsonLineFunc d) γ s t =
      pathConv (planarWilsonLine d) (planarWilsonLine d) γ s t := by
    rw [pathConv_def, pathConv_def]; simp_rw [planarWilsonLineFunc_apply]
  rw [← planarMGFExp_eq_nc2SeriesExp, ← planarWilsonLineFunc_def, planarWilsonLineFunc_apply] at h
  rwa [hconv] at h

/-- Explicit $2n$-simplex integral expansion of `planarWilsonLine d` (`\label{thm:complete}`,
`\label{eq:W-explicit}`). -/
theorem hasSum_planarWilsonLine_simplex (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ n * ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ π.val.IsNoncrossingMatching),
        ((∫ u in simplexSet (2 * n) s t,
          ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
            inner ℝ (deriv γ.1 (u k)) (deriv γ.1 (u (π.val k))) : ℝ) : ℂ))
      (planarWilsonLine d γ s t) := by
  simpa only [planarWilsonLine_def, planarMGF_eq_nc2Series] using
    hasSum_evSeries_nc2Series_simplex γ hst

end PlanarMGFAndWilsonLine

/-! ### Genus-$g$ Moment Generating Series and Connected Two-Trace Source Series -/

section GenusSeriesAndSource

variable {d : ℕ}

/-- Genus-$g$ moment generating series $W_g = \sum_I M_{I; g}\,\hat{x}_I$. -/
noncomputable def genusMGF (d g : ℕ) : NCSeries d :=
  ofWordCoeff (genusMoment d g)

theorem genusMGF_def (d g : ℕ) : genusMGF d g = ofWordCoeff (genusMoment d g) := by
  unfold genusMGF; rfl

@[simp]
theorem genusMGF_wordCoeff (d g : ℕ) (I : List (Fin d)) :
    wordCoeff (genusMGF d g) I = genusMoment d g I := by
  rw [genusMGF_def, wordCoeff_ofWordCoeff]

@[simp]
theorem genusMGF_zero (d : ℕ) : genusMGF d 0 = planarMGF d := by
  ext I; simp [planarMoment_def]

/-- Exponential growth bound on `genusMGF d g` for every genus $g \ge 0$. -/
theorem hasExpGrowth_genusMGF (d g : ℕ) : HasExpGrowth (genusMGF d g) := by
  obtain ⟨C, hC, r, hr, hb⟩ := exists_norm_genusMoment_bound d g
  exact ⟨C, hC, r, hr, fun I ↦ by simpa only [genusMGF_wordCoeff] using hb I⟩

/-- Genus-$g$ moment generating series in `NCSeriesExp d`. -/
noncomputable def genusMGFExp (d g : ℕ) : NCSeriesExp d :=
  ⟨genusMGF d g, hasExpGrowth_genusMGF d g⟩

theorem genusMGFExp_def (d g : ℕ) :
    genusMGFExp d g = ⟨genusMGF d g, hasExpGrowth_genusMGF d g⟩ := by
  unfold genusMGFExp; rfl

@[simp]
theorem genusMGFExp_coe (d g : ℕ) : (genusMGFExp d g : NCSeries d) = genusMGF d g := by
  unfold genusMGFExp; rfl

/-- Genus-$g$ Wilson line functional $\mathcal{W}_g(\gamma; s, t) = \mathrm{ev}_\gamma(W_g)_{s,t}$
(`\label{thm:genus-g}`). -/
noncomputable def genusWilsonLine (d g : ℕ) (γ : SmoothPath d) (s t : ℝ) : ℂ :=
  evSeries (genusMGF d g) γ.1 s t

theorem genusWilsonLine_def (d g : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    genusWilsonLine d g γ s t = evSeries (genusMGF d g) γ.1 s t := by
  unfold genusWilsonLine; rfl

/-- Genus-$g$ Wilson line packaged as a `SigFunctional d`. -/
noncomputable def genusWilsonLineFunc (d g : ℕ) : SigFunctional d :=
  evEquiv (genusMGFExp d g)

theorem genusWilsonLineFunc_def (d g : ℕ) :
    genusWilsonLineFunc d g = evEquiv (genusMGFExp d g) := by
  unfold genusWilsonLineFunc; rfl

@[simp]
theorem genusWilsonLineFunc_apply (d g : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    genusWilsonLineFunc d g γ s t = genusWilsonLine d g γ s t := by
  rw [genusWilsonLineFunc_def, evEquiv_apply, genusMGFExp_coe, genusWilsonLine_def]

@[simp]
theorem genusWilsonLine_zero_eq (d : ℕ) :
    genusWilsonLine d 0 = planarWilsonLine d := by
  ext γ s t; simp [genusWilsonLine_def, planarWilsonLine_def]

@[simp]
theorem genusWilsonLine_self (d g : ℕ) (γ : SmoothPath d) (s : ℝ) :
    genusWilsonLine d g γ s s = if g = 0 then 1 else 0 := by
  rw [genusWilsonLine_def, evSeries_def, tsum_eq_single ([] : List (Fin d))]
  · simp [genusMGF_wordCoeff, genusMoment_nil]
  · intro w hw; simp [pathSig_self, hw]

/-- Joint continuity of $(s, t) \mapsto \mathcal{W}_g(\gamma; s, t)$ for any smooth path `γ`. -/
theorem continuous_genusWilsonLine (d g : ℕ) (γ : SmoothPath d) :
    Continuous (fun p : ℝ × ℝ ↦ genusWilsonLine d g γ p.1 p.2) := by
  simpa only [← genusWilsonLineFunc_apply] using
    continuous_uncurry_sigFunctional (genusWilsonLineFunc d g) γ

/-- Word coefficients of the genus-$h$ connected two-trace source series
$\Delta_h = \sum_\mu \sum_{K, L} M^{\mathrm{conn}}_{K; L; h}\,\hat{x}_K\hat{x}_\mu
\hat{x}_L\hat{x}_\mu$ (`\label{eq:genus-exp-W-Delta}`). -/
noncomputable def connSourceCoeff (d h : ℕ) (w : List (Fin d)) : ℂ :=
  if hw : 0 < w.length then
    let I := w.dropLast
    let μ := w.getLast (List.length_pos_iff.mp hw)
    ∑ k : Fin I.length,
      if I.get k = μ then connGenusMoment d h (I.take k.1) (I.drop (k.1 + 1)) else 0
  else 0

@[simp]
theorem connSourceCoeff_nil (d h : ℕ) : connSourceCoeff d h ([] : List (Fin d)) = 0 := by
  unfold connSourceCoeff; simp

@[simp]
theorem connSourceCoeff_append_singleton (d h : ℕ) (I : List (Fin d)) (μ : Fin d) :
    connSourceCoeff d h (I ++ [μ]) =
      ∑ k : Fin I.length,
        if I.get k = μ then connGenusMoment d h (I.take k.1) (I.drop (k.1 + 1)) else 0 := by
  unfold connSourceCoeff
  rw [dite_eq_left (by simp)]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun x ↦ ?_
  have hget : (I ++ [μ]).dropLast.get x = I.get (finCongr (by simp) x) := by simp
  have hlast : (I ++ [μ]).getLast (List.length_pos_iff.mp (by simp)) = μ := List.getLast_concat
  simp only [hget, hlast, List.dropLast_concat]; rfl

/-- Genus-$h$ connected two-trace source series $\Delta_h \in \mathbb{C}\langle\langle\hat{x}
\rangle\rangle$. -/
noncomputable def connSourceSeries (d h : ℕ) : NCSeries d :=
  ofWordCoeff (connSourceCoeff d h)

theorem connSourceSeries_def (d h : ℕ) :
    connSourceSeries d h = ofWordCoeff (connSourceCoeff d h) := by
  unfold connSourceSeries; rfl

@[simp]
theorem connSourceSeries_wordCoeff (d h : ℕ) (w : List (Fin d)) :
    wordCoeff (connSourceSeries d h) w = connSourceCoeff d h w := by
  rw [connSourceSeries_def, wordCoeff_ofWordCoeff]

/-- Exponential growth bound on `connSourceSeries d h`. -/
theorem hasExpGrowth_connSourceSeries (d h : ℕ) : HasExpGrowth (connSourceSeries d h) := by
  obtain ⟨C, hC, r, hr, hb⟩ := exists_norm_connGenusMoment_bound d h
  let R : ℝ := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  refine ⟨C, hC, 2 * R, by positivity, fun w ↦ ?_⟩
  rw [connSourceSeries_wordCoeff]
  induction w using List.reverseRecOn with
  | nil =>
    simp only [connSourceCoeff_nil, norm_zero, List.length_nil, pow_zero, mul_one]
    exact hC.le
  | append_singleton I μ _ =>
    rw [connSourceCoeff_append_singleton]
    have hterm : ∀ k : Fin I.length,
        ‖if I.get k = μ then connGenusMoment d h (I.take k.1) (I.drop (k.1 + 1)) else 0‖ ≤
          C * R ^ I.length := fun k ↦ by
      split_ifs
      · have hklt : k.1 < I.length := k.2
        have hlen : (I.take k.1).length + (I.drop (k.1 + 1)).length ≤ I.length := by
          simp [List.length_take, List.length_drop]; omega
        calc ‖connGenusMoment d h (I.take k.1) (I.drop (k.1 + 1))‖
            ≤ C * r ^ ((I.take k.1).length + (I.drop (k.1 + 1)).length) :=
              hb (I.take k.1) (I.drop (k.1 + 1))
          _ ≤ C * R ^ ((I.take k.1).length + (I.drop (k.1 + 1)).length) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hr.le (le_max_left _ _) _) hC.le
          _ ≤ C * R ^ I.length :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hlen) hC.le
      · rw [norm_zero]; positivity
    have hI_le : (I.length : ℝ) ≤ (2 : ℝ) ^ (I ++ [μ]).length := by
      rw [List.length_append, List.length_singleton]
      exact_mod_cast (show I.length ≤ 2 ^ (I.length + 1) by
        have := Nat.lt_two_pow_self (n := I.length); omega)
    have hR_le : R ^ I.length ≤ R ^ (I ++ [μ]).length := by
      rw [List.length_append, List.length_singleton]
      exact pow_le_pow_right₀ hR (Nat.le_succ _)
    calc ‖∑ k : Fin I.length,
            if I.get k = μ then connGenusMoment d h (I.take k.1) (I.drop (k.1 + 1)) else 0‖
        ≤ ∑ _k : Fin I.length, (C * R ^ I.length) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = (I.length : ℝ) * (C * R ^ I.length) := by simp
      _ ≤ (2 : ℝ) ^ (I ++ [μ]).length * (C * R ^ (I ++ [μ]).length) :=
          mul_le_mul hI_le (mul_le_mul_of_nonneg_left hR_le hC.le) (by positivity) (by positivity)
      _ = C * (2 * R) ^ (I ++ [μ]).length := by rw [mul_pow]; ring

/-- Genus-$h$ connected source series packaged in `NCSeriesExp d`. -/
noncomputable def connSourceSeriesExp (d h : ℕ) : NCSeriesExp d :=
  ⟨connSourceSeries d h, hasExpGrowth_connSourceSeries d h⟩

theorem connSourceSeriesExp_def (d h : ℕ) :
    connSourceSeriesExp d h = ⟨connSourceSeries d h, hasExpGrowth_connSourceSeries d h⟩ := by
  unfold connSourceSeriesExp; rfl

@[simp]
theorem connSourceSeriesExp_coe (d h : ℕ) :
    (connSourceSeriesExp d h : NCSeries d) = connSourceSeries d h := by
  unfold connSourceSeriesExp; rfl

/-- Exact genus-$g$ Schwinger--Dyson identity in `NCSeries d` for $g \ge 1$:
$W_g = -\sum_{g_1 + g_2 = g} W_{g_1} \cdot \Phi(W_{g_2}) - \Delta_{g-1}$. -/
theorem genusMGF_sd_ncSeries (d : ℕ) {g : ℕ} (hg : 1 ≤ g) :
    genusMGF d g =
      -(∑ p ∈ Finset.antidiagonal g, genusMGF d p.1 * ncPhi (genusMGF d p.2)) -
        connSourceSeries d (g - 1) := by
  ext w
  induction w using List.reverseRecOn with
  | nil =>
    have hg0 : g ≠ 0 := by omega
    rw [genusMGF_wordCoeff, genusMoment_nil, ite_eq_right hg0, sub_wordCoeff, neg_wordCoeff,
      finset_sum_wordCoeff, connSourceSeries_wordCoeff, connSourceCoeff_nil, sub_zero,
      ← neg_zero, neg_inj]
    exact (Finset.sum_eq_zero fun p _ ↦ mul_ncPhi_nil_wordCoeff _ _).symm
  | append_singleton I μ _ =>
    rw [genusMGF_wordCoeff, genusMoment_sd d hg I μ, sub_wordCoeff, neg_wordCoeff,
      finset_sum_wordCoeff, connSourceSeries_wordCoeff, connSourceCoeff_append_singleton]
    simp_rw [mul_ncPhi_append_singleton_wordCoeff, genusMGF_wordCoeff]
    rw [← neg_add' (∑ p ∈ Finset.antidiagonal g, _), neg_inj,
      Finset.sum_comm (s := Finset.antidiagonal g), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp

end GenusSeriesAndSource

/-! ### Planar Connected Two-Point Path Functional $\mathcal{W}_{0,2}$ -/

section PlanarTwoPointFunctional

variable {d : ℕ}

/-- Planar connected two-point correlator $\mathcal{W}_{0,2}(\gamma; a, b; c, e) =
\sum_{I, J} M^{(0), \mathrm{c}}_{I; J}\,S^I_{a,b}(\gamma)\,S^J_{c,e}(\gamma)$
(`\label{eq:W02-signature-expansion}`). -/
noncomputable def planarTwoPoint (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) : ℂ :=
  ∑' p : List (Fin d) × List (Fin d),
    planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)

theorem planarTwoPoint_def (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    planarTwoPoint d γ a b c e =
      ∑' p : List (Fin d) × List (Fin d),
        planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) *
          (pathSig γ.1 c e p.2 : ℂ) := by
  unfold planarTwoPoint; rfl

private lemma summable_exp_bound_prod (d : ℕ) {C R₁ R₂ : ℝ} (hC : 0 ≤ C)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    Summable (fun p : List (Fin d) × List (Fin d) ↦
      C * (R₁ ^ p.1.length / (p.1.length.factorial : ℝ)) *
        (R₂ ^ p.2.length / (p.2.length.factorial : ℝ))) := by
  have h1 := summable_exp_bound d C R₁
  have h2 := summable_exp_bound d (1 : ℝ) R₂
  have hm := h1.mul_of_nonneg h2
    (fun w ↦ mul_nonneg hC (div_nonneg (pow_nonneg hR₁ _) (by positivity)))
    (fun w ↦ mul_nonneg zero_le_one (div_nonneg (pow_nonneg hR₂ _) (by positivity)))
  refine hm.congr fun p ↦ ?_; ring

/-- Uniform bound on `planarTwoPoint` terms over compact intervals $[-R, R]$. -/
private lemma norm_planarTwoPoint_term_le_bound {d : ℕ} (γ : SmoothPath d)
    {C r R : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hb : ∀ I J : List (Fin d), ‖planarConnMoment d I J‖ ≤ C * r ^ (I.length + J.length))
    {a b c e : ℝ} (ha : a ∈ Set.Icc (-R) R) (hb_mem : b ∈ Set.Icc (-R) R)
    (hc : c ∈ Set.Icc (-R) R) (he : e ∈ Set.Icc (-R) R)
    (p : List (Fin d) × List (Fin d)) :
    ‖planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)‖ ≤
      C * ((r * ∫ u in (-R)..R, ‖deriv γ.1 u‖) ^ p.1.length / (p.1.length.factorial : ℝ)) *
        ((r * ∫ u in (-R)..R, ‖deriv γ.1 u‖) ^ p.2.length / (p.2.length.factorial : ℝ)) := by
  let L : ℝ := ∫ u in (-R)..R, ‖deriv γ.1 u‖
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  have hint_R : IntervalIntegrable (fun u ↦ ‖deriv γ.1 u‖) volume (-R) R :=
    (γ.contDiff_one.continuous_deriv le_rfl).norm.intervalIntegrable _ _
  have hab_len : ∫ u in min a b..max a b, ‖deriv γ.1 u‖ ≤ L :=
    intervalIntegral.integral_mono_interval (le_min ha.1 hb_mem.1) min_le_max
      (max_le ha.2 hb_mem.2) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_R
  have hce_len : ∫ u in min c e..max c e, ‖deriv γ.1 u‖ ≤ L :=
    intervalIntegral.integral_mono_interval (le_min hc.1 he.1) min_le_max
      (max_le hc.2 he.2) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_R
  have hs1 : |pathSig γ.1 a b p.1| ≤ L ^ p.1.length / (p.1.length.factorial : ℝ) :=
    (abs_pathSig_le_factorial_any γ.contDiff_one a b p.1).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _)
          hab_len _) (by positivity))
  have hs2 : |pathSig γ.1 c e p.2| ≤ L ^ p.2.length / (p.2.length.factorial : ℝ) :=
    (abs_pathSig_le_factorial_any γ.contDiff_one c e p.2).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _)
          hce_len _) (by positivity))
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
    Real.norm_eq_abs]
  calc ‖planarConnMoment d p.1 p.2‖ * |pathSig γ.1 a b p.1| * |pathSig γ.1 c e p.2|
      ≤ (C * r ^ (p.1.length + p.2.length)) *
          (L ^ p.1.length / (p.1.length.factorial : ℝ)) *
          (L ^ p.2.length / (p.2.length.factorial : ℝ)) := by gcongr; exact hb p.1 p.2
    _ = C * ((r * L) ^ p.1.length / (p.1.length.factorial : ℝ)) *
          ((r * L) ^ p.2.length / (p.2.length.factorial : ℝ)) := by
        rw [pow_add, mul_pow, mul_pow]; ring

/-- Absolute summability of the signature expansion of `planarTwoPoint`. -/
theorem summable_norm_planarTwoPoint (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    Summable (fun p : List (Fin d) × List (Fin d) ↦
      ‖planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) *
        (pathSig γ.1 c e p.2 : ℂ)‖) := by
  obtain ⟨C, hC, r, hr, hb⟩ := exists_norm_connGenusMoment_bound d 0
  let R : ℝ := max (max |a| |b|) (max |c| |e|)
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))
  have ha : a ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb_m : b ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc : c ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_left _ _) (le_max_right _ _))
  have he : e ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_right _ _) (le_max_right _ _))
  have hconn : ∀ I J : List (Fin d), ‖planarConnMoment d I J‖ ≤ C * r ^ (I.length + J.length) :=
    fun I J ↦ by simpa only [planarConnMoment_def] using hb I J
  have hL : 0 ≤ r * ∫ u in (-R)..R, ‖deriv γ.1 u‖ := mul_nonneg hr.le
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_planarTwoPoint_term_le_bound γ hC.le hr.le hR hconn ha hb_m hc he)
    (summable_exp_bound_prod d hC.le hL hL)

/-- Summability of the signature expansion of `planarTwoPoint`. -/
theorem summable_planarTwoPoint (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    Summable (fun p : List (Fin d) × List (Fin d) ↦
      planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)) :=
  (summable_norm_planarTwoPoint d γ a b c e).of_norm

@[simp]
theorem planarTwoPoint_self_left (d : ℕ) (γ : SmoothPath d) (a c e : ℝ) :
    planarTwoPoint d γ a a c e = 0 := by
  rw [planarTwoPoint_def, show (fun p : List (Fin d) × List (Fin d) ↦
      planarConnMoment d p.1 p.2 * (pathSig γ.1 a a p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)) =
      fun _ ↦ 0 from funext fun ⟨I, J⟩ ↦ by cases I with
        | nil => simp
        | cons μ I' => simp [pathSig_self], tsum_zero]

@[simp]
theorem planarTwoPoint_self_right (d : ℕ) (γ : SmoothPath d) (a b c : ℝ) :
    planarTwoPoint d γ a b c c = 0 := by
  rw [planarTwoPoint_def, show (fun p : List (Fin d) × List (Fin d) ↦
      planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c c p.2 : ℂ)) =
      fun _ ↦ 0 from funext fun ⟨I, J⟩ ↦ by cases J with
        | nil => simp
        | cons μ J' => simp [pathSig_self], tsum_zero]

/-- Joint continuity of $(a, b, c, e) \mapsto \mathcal{W}_{0,2}(\gamma; a, b; c, e)$
for any smooth path `γ`. -/
theorem continuous_planarTwoPoint (d : ℕ) (γ : SmoothPath d) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      planarTwoPoint d γ q.1.1 q.1.2 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  obtain ⟨C, hC, r, hr, hb⟩ := exists_norm_connGenusMoment_bound d 0
  have hconn : ∀ I J : List (Fin d), ‖planarConnMoment d I J‖ ≤ C * r ^ (I.length + J.length) :=
    fun I J ↦ by simpa only [planarConnMoment_def] using hb I J
  let R : ℝ := max (max |q₀.1.1| |q₀.1.2|) (max |q₀.2.1| |q₀.2.2|) + 1
  have hR : 0 ≤ R := by
    have h0 : 0 ≤ |q₀.1.1| := abs_nonneg _
    have h1 : |q₀.1.1| ≤ max (max |q₀.1.1| |q₀.1.2|) (max |q₀.2.1| |q₀.2.2|) :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  let box : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) ×ˢ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  have hbox_nhds : box ∈ 𝓝 q₀ := by
    let openBox : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R) ×ˢ (Set.Ioo (-R) R ×ˢ Set.Ioo (-R) R)
    have hopen : IsOpen openBox :=
      (isOpen_Ioo.prod isOpen_Ioo).prod (isOpen_Ioo.prod isOpen_Ioo)
    have hmem : q₀ ∈ openBox := by
      have hm1 : |q₀.1.1| < R := by
        have := le_trans (le_max_left |q₀.1.1| |q₀.1.2|) (le_max_left _ (max |q₀.2.1| |q₀.2.2|))
        linarith
      have hm2 : |q₀.1.2| < R := by
        have := le_trans (le_max_right |q₀.1.1| |q₀.1.2|) (le_max_left _ (max |q₀.2.1| |q₀.2.2|))
        linarith
      have hm3 : |q₀.2.1| < R := by
        have := le_trans (le_max_left |q₀.2.1| |q₀.2.2|) (le_max_right (max |q₀.1.1| |q₀.1.2|) _)
        linarith
      have hm4 : |q₀.2.2| < R := by
        have := le_trans (le_max_right |q₀.2.1| |q₀.2.2|) (le_max_right (max |q₀.1.1| |q₀.1.2|) _)
        linarith
      exact ⟨⟨abs_lt.mp hm1, abs_lt.mp hm2⟩, ⟨abs_lt.mp hm3, abs_lt.mp hm4⟩⟩
    have hsub : openBox ⊆ box :=
      Set.prod_mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    exact Filter.mem_of_superset (hopen.mem_nhds hmem) hsub
  have hL : 0 ≤ r * ∫ u in (-R)..R, ‖deriv γ.1 u‖ := mul_nonneg hr.le
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  have hcont_on : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      planarTwoPoint d γ q.1.1 q.1.2 q.2.1 q.2.2) box := by
    refine continuousOn_tsum (u := fun p : List (Fin d) × List (Fin d) ↦
        C * ((r * ∫ u in (-R)..R, ‖deriv γ.1 u‖) ^ p.1.length / (p.1.length.factorial : ℝ)) *
          ((r * ∫ u in (-R)..R, ‖deriv γ.1 u‖) ^ p.2.length / (p.2.length.factorial : ℝ)))
      (fun p ↦ ?_) (summable_exp_bound_prod d hC.le hL hL)
      (fun p q hq ↦
        norm_planarTwoPoint_term_le_bound γ hC.le hr.le hR hconn hq.1.1 hq.1.2 hq.2.1 hq.2.2 p)
    have h1 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pathSig γ.1 q.1.1 q.1.2 p.1 : ℂ)) :=
      (Complex.continuous_ofReal.comp
        ((continuous_uncurry_pathSig γ.contDiff_one p.1).comp continuous_fst))
    have h2 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (pathSig γ.1 q.2.1 q.2.2 p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp
        ((continuous_uncurry_pathSig γ.contDiff_one p.2).comp continuous_snd))
    exact ((continuous_const.mul h1).mul h2).continuousOn
  exact hcont_on.continuousAt hbox_nhds

end PlanarTwoPointFunctional

end Papers.arxiv_2608_02861
