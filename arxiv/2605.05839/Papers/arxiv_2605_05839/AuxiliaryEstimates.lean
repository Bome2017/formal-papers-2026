module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.ConeGeometryAndPolar
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Auxiliary Jet Estimates, Dyadic Bounds, and Smooth Cutoff Extensions

This module formalizes the $k$-jet Leibniz estimate, equivalence between `jetMaxNorm` and
`iteratedFDeriv`, Lemma 3 (dyadic jet bounds on $a^\beta_j$), compact-subset jet bounds on
$a^\beta_j$ and $b^\beta_j$ away from $\mathcal{C}_1$, and ambient $C_c^\infty$ extensions of
smooth cone cutoffs from `arXiv:2605.05839`, while re-exporting
`Papers.arxiv_2605_05839.ConeGeometryAndPolar`.

## Main declarations

- `Papers.arxiv_2605_05839.jetMaxNorm_le_const_mul_iteratedFDeriv`,
  `Papers.arxiv_2605_05839.norm_iteratedFDeriv_le_const_mul_jetMaxNorm`,
  `Papers.arxiv_2605_05839.jetMaxNorm_mul_le`: pointwise equivalence of `jetMaxNorm` with
  `iteratedFDeriv` operator norms and $k$-jet Leibniz inequality.
- `Papers.arxiv_2605_05839.lemma3_jetMaxNorm_dyadicAmp_le`,
  `Papers.arxiv_2605_05839.jetMaxNorm_dyadicAmp_le_of_compact`,
  `Papers.arxiv_2605_05839.jetMaxNorm_shiftedDyadicAmp_le_of_compact`: Lemma 3 dyadic jet
  bounds and compact-subset estimates away from $\mathcal{C}_1$.
- `Papers.arxiv_2605_05839.exists_ambient_extension_of_isSmoothConeCutoff`: ambient
  $C_c^\infty(U \setminus \{0\})$ extension of any smooth cone cutoff.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Jet product bound `\label{prod-est}`, Lemma 3 `\label{aj-full-est}`, compact bounds
    `\label{aj-est}` and `\label{bj-est}` (lines 629–692, 818–844).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform LineDeriv RealInnerProductSpace
  SchwartzMap Topology

/-! ### 5. `jetMaxNorm` Leibniz Rule, `iteratedFDeriv` Equivalence, and Lemma 3 -/

private def idxListAux {m : ℕ} (r : ℕ) (emb : Fin r → Fin m) (α : MultiIndex m) : List (Fin m) :=
  Fin.foldr r (fun i L ↦ List.replicate (α (emb i)) (emb i) ++ L) []

private def multiIndexIdxList {m : ℕ} (α : MultiIndex m) : List (Fin m) :=
  idxListAux m id α

private def multiIndexBasisList {m : ℕ} (α : MultiIndex m) : List (EuclideanSpace ℝ (Fin m)) :=
  (multiIndexIdxList α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)

private theorem coordPartial_iterate_eq_iteratedFDerivAlong {m : ℕ} (i : Fin m) (c : ℕ)
    (g : EuclideanSpace ℝ (Fin m) → ℂ) :
    (coordPartial i)^[c] g =
      TauCeti.iteratedFDerivAlong ℝ (List.replicate c (EuclideanSpace.single i (1 : ℝ))) g := by
  induction c with
  | zero => simp [TauCeti.iteratedFDerivAlong_nil]
  | succ c ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ, TauCeti.iteratedFDerivAlong_cons]
    ext z; exact coordPartial_def i _ z

private theorem multiPartialAux_eq_iteratedFDerivAlong {m : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin m) (α : MultiIndex m) (f : EuclideanSpace ℝ (Fin m) → ℂ),
      Fin.foldr r (fun i g ↦ (coordPartial (emb i))^[α (emb i)] g) f =
        TauCeti.iteratedFDerivAlong ℝ
          ((idxListAux r emb α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)) f
  | 0, _, _, f => by simp [idxListAux, TauCeti.iteratedFDerivAlong_nil]
  | r + 1, emb, α, f => by
    simp only [idxListAux, Fin.foldr_succ, List.map_append, List.map_replicate,
      TauCeti.iteratedFDerivAlong_append]
    rw [coordPartial_iterate_eq_iteratedFDerivAlong]
    congr 1
    exact multiPartialAux_eq_iteratedFDerivAlong r (fun x ↦ emb x.succ) α f

private theorem multiPartialDeriv_eq_iteratedFDerivAlong {m : ℕ} (α : MultiIndex m)
    (f : EuclideanSpace ℝ (Fin m) → ℂ) :
    multiPartialDeriv α f = TauCeti.iteratedFDerivAlong ℝ (multiIndexBasisList α) f := by
  rw [multiPartialDeriv_def]
  exact multiPartialAux_eq_iteratedFDerivAlong m id α f

private theorem idxListAux_length {m : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin m) (α : MultiIndex m),
      (idxListAux r emb α).length = ∑ i : Fin r, α (emb i)
  | 0, _, _ => by simp [idxListAux]
  | r + 1, emb, α => by
    simp only [idxListAux, Fin.foldr_succ, List.length_append, List.length_replicate,
      Fin.sum_univ_succ]
    congr 1
    exact idxListAux_length r (fun x ↦ emb x.succ) α

private theorem multiIndexBasisList_length {m : ℕ} (α : MultiIndex m) :
    (multiIndexBasisList α).length = α.degree := by
  rw [multiIndexBasisList, List.length_map, multiIndexIdxList, idxListAux_length,
    MultiIndex.degree_def]
  rfl

private theorem idxListAux_count {m : ℕ} :
    ∀ (r : ℕ) (emb : Fin r → Fin m) (α : MultiIndex m) (a : Fin m),
      (idxListAux r emb α).count a = ∑ i : Fin r, if emb i = a then α (emb i) else 0
  | 0, _, _, _ => by simp [idxListAux]
  | r + 1, emb, α, a => by
    simp only [idxListAux, Fin.foldr_succ, List.count_append, List.count_replicate,
      Fin.sum_univ_succ, beq_iff_eq]
    congr 1
    exact idxListAux_count r (fun x ↦ emb x.succ) α a

private theorem multiIndexIdxList_count {m : ℕ} (α : MultiIndex m) (a : Fin m) :
    (multiIndexIdxList α).count a = α a := by
  rw [multiIndexIdxList, idxListAux_count]
  simp

private theorem exists_contDiff_eventuallyEq_of_contDiffAt {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → ℂ} {z : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ k f z) :
    ∃ F : EuclideanSpace ℝ (Fin m) → ℂ, ContDiff ℝ k F ∧ F =ᶠ[𝓝 z] f := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ k f w := hf.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hon : ContDiffOn ℝ k f (ball z r) := fun w hw ↦ (hball w hw).contDiffWithinAt
  obtain ⟨ψ, hψ_smooth, -, hψ_one, _, hψ_supp⟩ :=
    isCompact_singleton.exists_contDiff_cutoff (isOpen_ball (x := z) (ε := r))
      (singleton_subset_iff.mpr (mem_ball_self hr))
  refine ⟨fun w ↦ ψ w • f w,
    hon.contDiff_smul_of_tsupport_subset isOpen_ball (hψ_smooth.of_le (by simp)).contDiffOn
      hψ_supp, ?_⟩
  have hnhds : ψ ⁻¹' {1} ∈ 𝓝 z :=
    mem_nhds_iff.mpr ⟨interior (ψ ⁻¹' {1}), interior_subset, isOpen_interior,
      singleton_subset_iff.mp hψ_one⟩
  filter_upwards [hnhds] with w hw
  have hw1 : ψ w = 1 := mem_preimage.mp hw
  simp [hw1]

/-- Pointwise bound on `jetMaxNorm` by `iteratedFDeriv` operator norms (`C = 1`). -/
theorem jetMaxNorm_le_const_mul_iteratedFDeriv (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin m) → ℂ) (z : EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ k f z → ∀ B : ℝ, 0 ≤ B →
        (∀ j ≤ k, ‖iteratedFDeriv ℝ j f z‖ ≤ B) → jetMaxNorm f z k ≤ C * B := by
  refine ⟨1, zero_le_one, fun f z hf B _ hB ↦ ?_⟩
  rw [one_mul, jetMaxNorm_le_iff]
  obtain ⟨F, hF_smooth, hF_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hf
  intro α hα
  have hpart : multiPartialDeriv α f z = multiPartialDeriv α F z := by
    rw [multiPartialDeriv_eq_iteratedFDerivAlong, multiPartialDeriv_eq_iteratedFDerivAlong]
    exact (hF_eq.symm.iteratedFDerivAlong (multiIndexBasisList α)).eq_of_nhds
  let L := multiIndexBasisList α
  have hlen : L.length = α.degree := multiIndexBasisList_length α
  have hF_deg : ContDiff ℝ L.length F := hF_smooth.of_le (by exact_mod_cast hlen.trans_le hα)
  let v : Fin L.length → EuclideanSpace ℝ (Fin m) := fun t ↦ L[t]
  have hofFn : List.ofFn v = L := List.ofFn_getElem
  have hval : multiPartialDeriv α F z = iteratedFDeriv ℝ L.length F z v := by
    rw [multiPartialDeriv_eq_iteratedFDerivAlong]
    change TauCeti.iteratedFDerivAlong ℝ L F z = iteratedFDeriv ℝ L.length F z v
    conv_lhs => rw [← hofFn]
    exact TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hF_deg v z
  have hv_norm : ∀ t : Fin L.length, ‖v t‖ = 1 := by
    intro t
    have hmem : v t ∈ L := List.getElem_mem t.isLt
    rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
    rw [← hi, PiLp.norm_single, norm_one]
  have hiter_eq : iteratedFDeriv ℝ L.length F z = iteratedFDeriv ℝ L.length f z :=
    (hF_eq.iteratedFDeriv ℝ L.length).eq_of_nhds
  rw [hpart, hval, hiter_eq]
  calc ‖iteratedFDeriv ℝ L.length f z v‖
      ≤ ‖iteratedFDeriv ℝ L.length f z‖ * ∏ t : Fin L.length, ‖v t‖ :=
        (iteratedFDeriv ℝ L.length f z).le_opNorm v
    _ = ‖iteratedFDeriv ℝ L.length f z‖ := by simp [hv_norm]
    _ ≤ B := hB L.length (hlen.trans_le hα)

/-- Pointwise bound on `iteratedFDeriv` operator norms by `jetMaxNorm`. -/
theorem norm_iteratedFDeriv_le_const_mul_jetMaxNorm (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin m) → ℂ) (z : EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ k f z → ∀ j ≤ k, ‖iteratedFDeriv ℝ j f z‖ ≤ C * jetMaxNorm f z k := by
  let C : ℝ := (max 1 m : ℝ) ^ k
  refine ⟨C, by positivity, fun f z hf j hjk ↦ ?_⟩
  obtain ⟨F, hF_smooth, hF_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hf
  have hF_j : ContDiff ℝ j F := hF_smooth.of_le (by exact_mod_cast hjk)
  have hjet_eq : jetMaxNorm F z k = jetMaxNorm f z k := by
    simp only [jetMaxNorm_def]
    refine Finset.sup'_congr (jetIndexFinset_nonempty m k) rfl fun α _ ↦ ?_
    congr 1
    rw [multiPartialDeriv_eq_iteratedFDerivAlong, multiPartialDeriv_eq_iteratedFDerivAlong]
    exact (hF_eq.iteratedFDerivAlong (multiIndexBasisList α)).eq_of_nhds
  rw [← (hF_eq.iteratedFDeriv ℝ j).eq_of_nhds, ← hjet_eq]
  have hC_nn : 0 ≤ C := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC_nn (jetMaxNorm_nonneg F z))
    fun v ↦ ?_
  have hv_expand : v = fun t : Fin j ↦
      ∑ i : Fin m, (v t i) • EuclideanSpace.single i (1 : ℝ) := by
    ext t a
    simp [Finset.sum_apply, Pi.single_apply]
  have hval : iteratedFDeriv ℝ j F z v =
      ∑ I : Fin j → Fin m, (∏ t : Fin j, v t (I t)) •
        iteratedFDeriv ℝ j F z (fun t ↦ EuclideanSpace.single (I t) (1 : ℝ)) := by
    conv_lhs => rw [hv_expand]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    exact ContinuousMultilinearMap.map_smul_univ (iteratedFDeriv ℝ j F z)
      (fun t ↦ v t (I t)) (fun t ↦ EuclideanSpace.single (I t) (1 : ℝ))
  rw [hval]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ I : Fin j → Fin m,
      ‖(∏ t : Fin j, v t (I t)) •
        iteratedFDeriv ℝ j F z (fun t ↦ EuclideanSpace.single (I t) (1 : ℝ))‖ ≤
        jetMaxNorm F z k * ∏ t : Fin j, ‖v t‖ := by
    intro I
    let αI : MultiIndex m := fun a ↦ (List.ofFn I).count a
    have hperm_idx : (List.ofFn I).Perm (multiIndexIdxList αI) :=
      List.perm_iff_count.mpr fun a ↦ (multiIndexIdxList_count αI a).symm
    have hdeg : αI.degree = j := by
      rw [← multiIndexBasisList_length αI, multiIndexBasisList, List.length_map,
        ← hperm_idx.length_eq, List.length_ofFn]
    have hperm_vec :
        (List.ofFn fun t ↦ EuclideanSpace.single (I t) (1 : ℝ)).Perm (multiIndexBasisList αI) := by
      have hmap : (List.ofFn I).map (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
          List.ofFn fun t ↦ EuclideanSpace.single (I t) (1 : ℝ) := by
        simp [List.map_ofFn, Function.comp_def]
      rw [← hmap]
      exact hperm_idx.map _
    have hiter_eq : iteratedFDeriv ℝ j F z (fun t ↦ EuclideanSpace.single (I t) (1 : ℝ)) =
        multiPartialDeriv αI F z := by
      rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hF_j,
        multiPartialDeriv_eq_iteratedFDerivAlong]
      exact congrFun (hperm_vec.iteratedFDerivAlong_eq hF_j (by simp)) z
    have hprod_le : |∏ t : Fin j, v t (I t)| ≤ ∏ t : Fin j, ‖v t‖ := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun t _ ↦ abs_nonneg (v t (I t)))
        fun t _ ↦ PiLp.norm_apply_le (v t) (I t)
    rw [norm_smul, Real.norm_eq_abs, hiter_eq, mul_comm]
    exact mul_le_mul (norm_multiPartialDeriv_le_jetMaxNorm (hdeg.trans_le hjk) F z) hprod_le
      (abs_nonneg _) (jetMaxNorm_nonneg F z)
  calc ∑ I : Fin j → Fin m, ‖(∏ t : Fin j, v t (I t)) •
          iteratedFDeriv ℝ j F z (fun t ↦ EuclideanSpace.single (I t) (1 : ℝ))‖
      ≤ ∑ _I : Fin j → Fin m, jetMaxNorm F z k * ∏ t : Fin j, ‖v t‖ :=
        Finset.sum_le_sum fun I _ ↦ hterm I
    _ = ((m : ℝ) ^ j) * (jetMaxNorm F z k * ∏ t : Fin j, ‖v t‖) := by
        simp [Finset.sum_const, Fintype.card_fin]
    _ ≤ C * jetMaxNorm F z k * ∏ t : Fin j, ‖v t‖ := by
        have hm_pow : (m : ℝ) ^ j ≤ C := by
          dsimp [C]
          calc (m : ℝ) ^ j ≤ (max 1 m : ℝ) ^ j :=
                pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast le_max_right 1 m) j
            _ ≤ (max 1 m : ℝ) ^ k :=
                pow_le_pow_right₀ (by exact_mod_cast le_max_left 1 m) hjk
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_pow
          (jetMaxNorm_nonneg F z)) ?_
        exact Finset.prod_nonneg fun t _ ↦ norm_nonneg (v t)

/-- Pointwise $k$-jet Leibniz inequality:
$|f g|_{z, k} \le C |f|_{z, k} |g|_{z, k}$. -/
theorem jetMaxNorm_mul_le (m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : EuclideanSpace ℝ (Fin m) → ℂ) (z : EuclideanSpace ℝ (Fin m)),
      ContDiffAt ℝ k f z → ContDiffAt ℝ k g z →
        jetMaxNorm (fun w ↦ f w * g w) z k ≤ C * jetMaxNorm f z k * jetMaxNorm g z k := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := norm_iteratedFDeriv_le_const_mul_jetMaxNorm m k
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := jetMaxNorm_le_const_mul_iteratedFDeriv m k
  refine ⟨C₂ * (2 ^ k : ℝ) * C₁ * C₁, by positivity, fun f g z hf hg ↦ ?_⟩
  obtain ⟨F, hF_smooth, hF_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hf
  obtain ⟨G, hG_smooth, hG_eq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hg
  have hprod_at : ContDiffAt ℝ k (fun w ↦ f w * g w) z := hf.mul hg
  have hFG_eq : (fun w ↦ F w * G w) =ᶠ[𝓝 z] fun w ↦ f w * g w := hF_eq.mul hG_eq
  let B : ℝ := (2 ^ k : ℝ) * (C₁ * jetMaxNorm f z k) * (C₁ * jetMaxNorm g z k)
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hC₁_nn (jetMaxNorm_nonneg f z)))
      (mul_nonneg hC₁_nn (jetMaxNorm_nonneg g z))
  have hbound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun w ↦ f w * g w) z‖ ≤ B := by
    intro j hjk
    rw [← (hFG_eq.iteratedFDeriv ℝ j).eq_of_nhds]
    have hle := norm_iteratedFDeriv_mul_le hF_smooth hG_smooth z (n := j) (by exact_mod_cast hjk)
    refine hle.trans ?_
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i F z‖ * ‖iteratedFDeriv ℝ (j - i) G z‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            (C₁ * jetMaxNorm f z k) * (C₁ * jetMaxNorm g z k) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hFi : ‖iteratedFDeriv ℝ i F z‖ ≤ C₁ * jetMaxNorm f z k := by
            rw [(hF_eq.iteratedFDeriv ℝ i).eq_of_nhds]
            exact hC₁ f z hf i (hij.trans hjk)
          have hGi : ‖iteratedFDeriv ℝ (j - i) G z‖ ≤ C₁ * jetMaxNorm g z k := by
            rw [(hG_eq.iteratedFDeriv ℝ (j - i)).eq_of_nhds]
            exact hC₁ g z hg (j - i) ((Nat.sub_le j i).trans hjk)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hFi (Nat.cast_nonneg _)) hGi
            (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg hC₁_nn (jetMaxNorm_nonneg f z)))
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
            (C₁ * jetMaxNorm f z k) * (C₁ * jetMaxNorm g z k) := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ ≤ B := by
          have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hsum]
          dsimp [B]
          have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hjk
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
            (mul_nonneg hC₁_nn (jetMaxNorm_nonneg f z)))
            (mul_nonneg hC₁_nn (jetMaxNorm_nonneg g z))
  calc jetMaxNorm (fun w ↦ f w * g w) z k ≤ C₂ * B := hC₂ _ z hprod_at B hB_nn hbound
    _ = (C₂ * (2 ^ k : ℝ) * C₁ * C₁) * jetMaxNorm f z k * jetMaxNorm g z k := by dsimp [B]; ring

/-- Global smoothness of `coneCutoff χTil` on $\mathbb{R}^{N+2}$ for `IsDyadicCutoff χTil`. -/
theorem contDiff_coneCutoff {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    ContDiff ℝ ∞ (coneCutoff (d := d) (n := n) χTil) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_lt_of_isDyadicCutoff hχ
  have hsq_eq : ∀ z : Spacetime d n, (‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2 = ⟪z, z⟫_ℝ / 2 := by
    intro z; rw [← norm_sq_spacetime_eq, real_inner_self_eq_norm_sq]
  have hsq_smooth : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ ⟪z, z⟫_ℝ / 2) :=
    (contDiff_id.inner ℝ contDiff_id).div_const 2
  rw [contDiff_iff_contDiffAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hr_pos : 0 < Real.sqrt 2 * δ := by positivity
    filter_upwards [ball_mem_nhds (0 : Spacetime d n) hr_pos] with z hz
    have hnorm : ‖z‖ < Real.sqrt 2 * δ := by simpa using hz
    have hsqrt_lt : Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) < δ := by
      rw [← norm_sq_spacetime_eq, Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z),
        div_lt_iff₀ (Real.sqrt_pos.mpr two_pos)]
      linarith
    rw [coneCutoff_def]
    by_contra hne
    exact hsqrt_lt.not_gt (hδ _ (subset_tsupport χTil hne))
  · have hpos : ⟪z₀, z₀⟫_ℝ / 2 ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz₀)) two_ne_zero
    refine (hχ.contDiff.contDiffAt.comp z₀ (hsq_smooth.contDiffAt.sqrt hpos)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [coneCutoff_def, hsq_eq]

/-- Compact support of `coneCutoff χTil` on $\mathbb{R}^{N+2}$ for `IsDyadicCutoff χTil`. -/
theorem hasCompactSupport_coneCutoff {d n : ℕ} {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) :
    HasCompactSupport (coneCutoff (d := d) (n := n) χTil) := by
  obtain ⟨R, hR⟩ := hχ.hasCompactSupport.isBounded.subset_closedBall 0
  let R' : ℝ := Real.sqrt 2 * max R 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Spacetime d n) R')
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hmem : Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) ∈ tsupport χTil :=
    subset_tsupport χTil (by rwa [Function.mem_support, coneCutoff_def] at hz)
  have hle : Real.sqrt ((‖fstX z‖ ^ 2 + ‖sndY z‖ ^ 2) / 2) ≤ max R 0 := by
    have h1 := mem_closedBall_zero_iff.mp (hR hmem)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    exact h1.trans (le_max_left R 0)
  rw [← norm_sq_spacetime_eq, Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z),
    div_le_iff₀ (Real.sqrt_pos.mpr two_pos)] at hle
  linarith

private theorem contDiff_symbolPoly_spacetime {d n : ℕ} (β : MultiIndex ((d + 1) + (n + 1))) :
    ContDiff ℝ ∞ (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) := by
  have h1 : ContDiff ℝ ∞ (fun z : Spacetime d n ↦
      ∏ a : Fin (d + 1), (Complex.I * ((fstXCLM d n z) a : ℂ)) ^ β (Fin.castAdd (n + 1) a)) := by
    refine contDiff_prod fun a _ ↦ ?_
    have hcoord : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ (fstXCLM d n z) a) :=
      ((EuclideanSpace.proj a).comp (fstXCLM d n)).contDiff
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hcoord)).pow _
  have h2 : ContDiff ℝ ∞ (fun z : Spacetime d n ↦
      ∏ b : Fin (n + 1), (-Complex.I * ((sndYCLM d n z) b : ℂ)) ^ β (Fin.natAdd (d + 1) b)) := by
    refine contDiff_prod fun b _ ↦ ?_
    have hcoord : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ (sndYCLM d n z) b) :=
      ((EuclideanSpace.proj b).comp (sndYCLM d n)).contDiff
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hcoord)).pow _
  have heq : (fun z : Spacetime d n ↦ symbolPoly β (fstX z) (sndY z)) =
      fun z ↦ (∏ a : Fin (d + 1), (Complex.I * ((fstXCLM d n z) a : ℂ)) ^
          β (Fin.castAdd (n + 1) a)) *
        (∏ b : Fin (n + 1), (-Complex.I * ((sndYCLM d n z) b : ℂ)) ^
          β (Fin.natAdd (d + 1) b)) := by
    ext z; rw [symbolPoly_def, fstXCLM_apply, sndYCLM_apply]
  rw [heq]
  exact h1.mul h2

/-- Continuous linear map $z \mapsto (\Upsilon_0(z), \overline{\xi}, \overline{\eta})$. -/
private def initProjCLM (d n : ℕ) : Spacetime d n →L[ℝ] InitSpace d n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))
      map_add' := fun z w ↦ by
        have hu : upsilon0 (z + w) = upsilon0 z + upsilon0 w := by
          simp [upsilon0_def]; ring
        rw [hu, fstX_add, tailCoords_add, sndY_add, tailCoords_add, mkInit_add]
      map_smul' := fun r z ↦ by
        have hu : upsilon0 (r • z) = r * upsilon0 z := by
          simp [upsilon0_def]; ring
        simp [hu, mkInit_smul] }

private theorem dyadicAmp_eq_factored {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) (χTil : ℝ → ℝ)
    (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) (z : Spacetime d n) :
    dyadicAmp v₀ χTil β j z =
      ((2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ) *
        ((coneCutoff χTil z : ℂ) * symbolPoly β (fstX z) (sndY z) * ((|upsilon0 z| : ℝ) : ℂ)) *
        initFourierSchwartz v₀ (((2 : ℝ) ^ j) • initProjCLM d n z) := by
  have hs_pos : 0 < (2 : ℝ) ^ j := by positivity
  have hups0 : upsilon0 (((2 : ℝ) ^ j) • z) = (2 : ℝ) ^ j * upsilon0 z := by
    simp [upsilon0_def, mul_add]
  have habs : |upsilon0 (((2 : ℝ) ^ j) • z)| = (2 : ℝ) ^ j * |upsilon0 z| := by
    rw [hups0, abs_mul, abs_of_pos hs_pos]
  have hzpow : (((2 : ℝ) ^ j : ℝ) : ℂ) ^ β.degree * (((2 : ℝ) ^ j : ℝ) : ℂ) =
      (((2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ) := by
    rw [zpow_mul', zpow_natCast, add_comm 1 β.degree, pow_succ]
    push_cast; rfl
  rw [dyadicAmp_def, coneAmpDeriv_def, coneAmp_def, fstX_smul, sndY_smul, symbolPoly_smul, habs,
    tailCoords_smul, tailCoords_smul, initFourier_eq_initFourierSchwartz, hups0, mkInit_smul]
  dsimp [initProjCLM]
  calc (coneCutoff χTil z : ℂ) *
        ((((2 : ℝ) ^ j : ℝ) : ℂ) ^ β.degree * symbolPoly β (fstX z) (sndY z) *
          (((2 * Real.pi * ((2 : ℝ) ^ j * |upsilon0 z|) : ℝ) : ℂ) *
            initFourierSchwartz v₀ (((2 : ℝ) ^ j) •
              mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z)))))
      = (((2 * Real.pi : ℝ) : ℂ) *
            ((((2 : ℝ) ^ j : ℝ) : ℂ) ^ β.degree * (((2 : ℝ) ^ j : ℝ) : ℂ))) *
          ((coneCutoff χTil z : ℂ) * symbolPoly β (fstX z) (sndY z) * ((|upsilon0 z| : ℝ) : ℂ)) *
          initFourierSchwartz v₀ (((2 : ℝ) ^ j) •
            mkInit (upsilon0 z) (tailCoords (fstX z)) (tailCoords (sndY z))) := by
        push_cast; ring
    _ = _ := by rw [hzpow]; push_cast; ring

/-- Global continuity of `dyadicAmp` on $\mathbb{R}^{N+2}$. -/
theorem continuous_dyadicAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) :
    Continuous (dyadicAmp v₀ χTil β j) := by
  have heq : dyadicAmp v₀ χTil β j = fun z ↦
      ((2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ) *
        ((coneCutoff χTil z : ℂ) * symbolPoly β (fstX z) (sndY z) * ((|upsilon0 z| : ℝ) : ℂ)) *
        initFourierSchwartz v₀ (((2 : ℝ) ^ j) • initProjCLM d n z) := by
    ext z; exact dyadicAmp_eq_factored v₀ χTil β j z
  rw [heq]
  refine ((continuous_const.mul (((Complex.continuous_ofReal.comp
    (contDiff_coneCutoff hχ).continuous).mul (contDiff_symbolPoly_spacetime β).continuous).mul
      (Complex.continuous_ofReal.comp contDiff_upsilon0.continuous.abs))).mul ?_)
  exact (initFourierSchwartz v₀).smooth'.continuous.comp
    (((2 : ℝ) ^ j) • initProjCLM d n).continuous

/-- Compact support of `dyadicAmp` on $\mathbb{R}^{N+2}$. -/
theorem hasCompactSupport_dyadicAmp {d n : ℕ} (v₀ : InitSpace d n → ℂ) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) :
    HasCompactSupport (dyadicAmp v₀ χTil β j) := by
  have hcut : HasCompactSupport (fun z : Spacetime d n ↦ (coneCutoff χTil z : ℂ)) :=
    HasCompactSupport.comp_left (hasCompactSupport_coneCutoff hχ) Complex.ofReal_zero
  have heq : dyadicAmp v₀ χTil β j = fun z ↦
      (coneCutoff χTil z : ℂ) * coneAmpDeriv v₀ β (((2 : ℝ) ^ j) • z) := by
    ext z; exact dyadicAmp_def v₀ χTil β j z
  rw [heq]
  exact hcut.mul_right

/-- Global continuity of `shiftedDyadicAmp` on $\mathbb{R}^{N+2}$. -/
theorem continuous_shiftedDyadicAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (j : ℤ) :
    Continuous (shiftedDyadicAmp v₀ χTil β X Y j) := by
  have heq : shiftedDyadicAmp v₀ χTil β X Y j = fun z ↦
      dyadicAmp v₀ χTil β j z * Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪X, fstXCLM d n z⟫_ℝ - ⟪Y, sndYCLM d n z⟫_ℝ) : ℝ) : ℂ)) := by
    ext z; simp [shiftedDyadicAmp_def]
  rw [heq]
  refine (continuous_dyadicAmp v₀ hχ β j).mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul
      (((continuous_const.inner (fstXCLM d n).continuous)).sub
        (continuous_const.inner (sndYCLM d n).continuous))))))

/-- Compact support of `shiftedDyadicAmp` on $\mathbb{R}^{N+2}$. -/
theorem hasCompactSupport_shiftedDyadicAmp {d n : ℕ} (v₀ : InitSpace d n → ℂ) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (j : ℤ) :
    HasCompactSupport (shiftedDyadicAmp v₀ χTil β X Y j) := by
  have heq : shiftedDyadicAmp v₀ χTil β X Y j = fun z ↦
      dyadicAmp v₀ χTil β j z * Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪X, fstX z⟫_ℝ - ⟪Y, sndY z⟫_ℝ) : ℝ) : ℂ)) := by
    ext z; exact shiftedDyadicAmp_def v₀ χTil β X Y j z
  rw [heq]
  exact (hasCompactSupport_dyadicAmp v₀ hχ β j).mul_right

/-- Smoothness of `dyadicAmp` on $\{\Upsilon_0 \neq 0\}$. -/
theorem contDiffOn_dyadicAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (j : ℤ) :
    ContDiffOn ℝ ∞ (dyadicAmp v₀ χTil β j) {z : Spacetime d n | upsilon0 z ≠ 0} := by
  intro z₀ hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  let cJ : ℂ := ((2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ)
  let Ppos : Spacetime d n → ℂ := fun z ↦
    (coneCutoff χTil z : ℂ) * symbolPoly β (fstX z) (sndY z) * ((upsilon0 z : ℝ) : ℂ)
  have hPpos : ContDiff ℝ ∞ Ppos :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_coneCutoff hχ)).mul
      (contDiff_symbolPoly_spacetime β)).mul (Complex.ofRealCLM.contDiff.comp contDiff_upsilon0))
  have hsch : ContDiff ℝ ∞ (fun z : Spacetime d n ↦
      initFourierSchwartz v₀ (((2 : ℝ) ^ j) • initProjCLM d n z)) :=
    (initFourierSchwartz v₀).smooth'.comp (((2 : ℝ) ^ j) • initProjCLM d n).contDiff
  rcases lt_or_gt_of_ne hz₀ with hneg | hpos
  · refine (((contDiff_const (c := cJ)).mul hPpos.neg).mul hsch).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt contDiff_upsilon0.continuous continuous_const).mem_nhds hneg]
      with z hz
    rw [dyadicAmp_eq_factored, abs_of_neg hz]
    dsimp [Ppos, cJ]; push_cast; ring
  · refine (((contDiff_const (c := cJ)).mul hPpos).mul hsch).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const contDiff_upsilon0.continuous).mem_nhds hpos]
      with z hz
    rw [dyadicAmp_eq_factored, abs_of_pos hz]

/-- Smoothness of `shiftedDyadicAmp` on $\{\Upsilon_0 \neq 0\}$. -/
theorem contDiffOn_shiftedDyadicAmp {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    (X : SpaceX d) (Y : SpaceY n) (j : ℤ) :
    ContDiffOn ℝ ∞ (shiftedDyadicAmp v₀ χTil β X Y j) {z : Spacetime d n | upsilon0 z ≠ 0} := by
  have hexp : ContDiff ℝ ∞ (fun z : Spacetime d n ↦ Complex.exp (Complex.I *
      (((2 : ℝ) ^ j * (⟪X, fstXCLM d n z⟫_ℝ - ⟪Y, sndYCLM d n z⟫_ℝ) : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (((contDiff_const.inner ℝ (fstXCLM d n).contDiff)).sub
        (contDiff_const.inner ℝ (sndYCLM d n).contDiff)))))
  have heq : shiftedDyadicAmp v₀ χTil β X Y j = fun z ↦
      dyadicAmp v₀ χTil β j z * Complex.exp (Complex.I *
        (((2 : ℝ) ^ j * (⟪X, fstXCLM d n z⟫_ℝ - ⟪Y, sndYCLM d n z⟫_ℝ) : ℝ) : ℂ)) := by
    ext z; simp [shiftedDyadicAmp_def]
  rw [heq]
  exact (contDiffOn_dyadicAmp v₀ hχ β j).mul hexp.contDiffOn

/-- **Lemma 3**: $k$-jet bound on $a^\beta_j(\xi, \eta)$ for
$\xi_0 + \eta_0 \neq 0$, $j \in \mathbb{Z}$, and $M \in \mathbb{N}$. -/
theorem lemma3_jetMaxNorm_dyadicAmp_le {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ)) {χTil : ℝ → ℝ}
    (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1))) (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Spacetime d n), upsilon0 z ≠ 0 → ∀ j : ℤ,
      jetMaxNorm (dyadicAmp v₀ χTil β j) z k ≤
        C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) /
          (1 + (2 : ℝ) ^ j *
            (|upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖)) ^ M := by
  let mDim := (d + 1) + (n + 1)
  obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := jetMaxNorm_mul_le mDim k
  obtain ⟨C_jet, hC_jet_nn, hC_jet⟩ := jetMaxNorm_le_const_mul_iteratedFDeriv mDim k
  let Ppos : Spacetime d n → ℂ := fun z ↦
    (coneCutoff χTil z : ℂ) * symbolPoly β (fstX z) (sndY z) * ((upsilon0 z : ℝ) : ℂ)
  have hPpos_smooth : ContDiff ℝ ∞ Ppos :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_coneCutoff hχ)).mul
      (contDiff_symbolPoly_spacetime β)).mul (Complex.ofRealCLM.contDiff.comp contDiff_upsilon0))
  have hPpos_cpt : HasCompactSupport Ppos := by
    have hcut : HasCompactSupport (fun z : Spacetime d n ↦ (coneCutoff χTil z : ℂ)) :=
      HasCompactSupport.comp_left (hasCompactSupport_coneCutoff hχ) Complex.ofReal_zero
    exact hcut.mul_right.mul_right
  have hB_P : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ k, ∀ z : Spacetime d n, ‖iteratedFDeriv ℝ i Ppos z‖ ≤ B := by
    have hex : ∀ i : ℕ, ∃ B_i : ℝ, 0 ≤ B_i ∧ ∀ z, ‖iteratedFDeriv ℝ i Ppos z‖ ≤ B_i := by
      intro i
      obtain ⟨B_i, hB_i⟩ := (hPpos_smooth.continuous_iteratedFDeriv
        (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hPpos_cpt.iteratedFDeriv (𝕜 := ℝ) i)
      exact ⟨max B_i 0, le_max_right _ _, fun z ↦ (hB_i z).trans (le_max_left _ _)⟩
    choose B_fn hB_nn hB_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one B_fn,
      (hB_nn 0).trans (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun i hi z ↦ (hB_le i z).trans
        (Finset.le_sup' B_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩
  obtain ⟨B_P, hB_P_nn, hB_P_le⟩ := hB_P
  let φ : 𝓢(InitSpace d n, ℂ) := initFourierSchwartz v₀
  have hD_sch : ∃ D : ℝ, 0 ≤ D ∧ ∀ m ≤ k, ∀ x : InitSpace d n,
      (1 + ‖x‖ ^ M) * ‖iteratedFDeriv ℝ m φ x‖ ≤ D := by
    have hex : ∀ m : ℕ, ∃ D_m : ℝ, 0 ≤ D_m ∧ ∀ x : InitSpace d n,
        (1 + ‖x‖ ^ M) * ‖iteratedFDeriv ℝ m φ x‖ ≤ D_m := by
      intro m
      obtain ⟨C0, hC0_pos, hC0⟩ := φ.decay 0 m
      obtain ⟨CM, hCM_pos, hCM⟩ := φ.decay M m
      refine ⟨C0 + CM, by positivity, fun x ↦ ?_⟩
      have h0 := hC0 x; simp only [pow_zero, one_mul] at h0
      linarith [hCM x]
    choose D_fn hD_nn hD_le using hex
    refine ⟨(Finset.range (k + 1)).sup' Finset.nonempty_range_add_one D_fn,
      (hD_nn 0).trans (Finset.le_sup' D_fn (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
      fun m hm x ↦ (hD_le m x).trans
        (Finset.le_sup' D_fn (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))⟩
  obtain ⟨D_sch, hD_sch_nn, hD_sch_le⟩ := hD_sch
  let L_norm : ℝ := max 1 ‖initProjCLM d n‖
  let C : ℝ := 2 * Real.pi * C_mul * (C_jet * B_P) * (C_jet * L_norm ^ k * (4 ^ M : ℝ) * D_sch)
  refine ⟨C, by positivity, fun z hz j ↦ ?_⟩
  let Ptil : Spacetime d n → ℂ := fun w ↦
    ((2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ) *
      ((coneCutoff χTil w : ℂ) * symbolPoly β (fstX w) (sndY w) * ((|upsilon0 w| : ℝ) : ℂ))
  let gj : Spacetime d n → ℂ := fun w ↦ φ (((2 : ℝ) ^ j) • initProjCLM d n w)
  have hgj_smooth : ContDiff ℝ ∞ gj :=
    φ.smooth'.comp (((2 : ℝ) ^ j) • initProjCLM d n).contDiff
  have hPtil_at : ContDiffAt ℝ k Ptil z ∧
      jetMaxNorm Ptil z k ≤
        2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) * (C_jet * B_P) := by
    let cJ : ℂ := ((2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) : ℝ) : ℂ)
    have hcJ_norm : ‖cJ‖ = 2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · have heq : Ptil =ᶠ[𝓝 z] fun w ↦ -cJ * Ppos w := by
        filter_upwards [(isOpen_lt contDiff_upsilon0.continuous continuous_const).mem_nhds hneg]
          with w hw
        dsimp [Ptil, Ppos, cJ]; rw [abs_of_neg hw]; push_cast; ring
      have hat : ContDiffAt ℝ k Ptil z :=
        (((contDiff_const (c := -cJ)).mul hPpos_smooth).of_le
          (by simp)).contDiffAt.congr_of_eventuallyEq heq
      refine ⟨hat, ?_⟩
      refine hC_jet Ptil z hat (‖cJ‖ * B_P) (mul_nonneg (norm_nonneg _) hB_P_nn) (fun i hik ↦ ?_)
        |>.trans_eq (by rw [hcJ_norm]; ring)
      rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
      have hlin := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
        (ContinuousLinearMap.mul ℝ ℂ (-cJ))
        ((hPpos_smooth.of_le (by simp)).contDiffAt (x := z))
        (N := (k : WithTop ℕ∞)) (by exact_mod_cast hik)
      have hop : ‖ContinuousLinearMap.mul ℝ ℂ (-cJ)‖ ≤ ‖cJ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
        simp
      exact hlin.trans (mul_le_mul hop (hB_P_le i hik z) (norm_nonneg _) (norm_nonneg _))
    · have heq : Ptil =ᶠ[𝓝 z] fun w ↦ cJ * Ppos w := by
        filter_upwards [(isOpen_lt continuous_const contDiff_upsilon0.continuous).mem_nhds hpos]
          with w hw
        dsimp [Ptil, Ppos, cJ]; rw [abs_of_pos hw]
      have hat : ContDiffAt ℝ k Ptil z :=
        (((contDiff_const (c := cJ)).mul hPpos_smooth).of_le
          (by simp)).contDiffAt.congr_of_eventuallyEq heq
      refine ⟨hat, ?_⟩
      refine hC_jet Ptil z hat (‖cJ‖ * B_P) (mul_nonneg (norm_nonneg _) hB_P_nn) (fun i hik ↦ ?_)
        |>.trans_eq (by rw [hcJ_norm]; ring)
      rw [(heq.iteratedFDeriv ℝ i).eq_of_nhds]
      have hlin := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
        (ContinuousLinearMap.mul ℝ ℂ cJ)
        ((hPpos_smooth.of_le (by simp)).contDiffAt (x := z))
        (N := (k : WithTop ℕ∞)) (by exact_mod_cast hik)
      have hop : ‖ContinuousLinearMap.mul ℝ ℂ cJ‖ ≤ ‖cJ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
        simp
      exact hlin.trans (mul_le_mul hop (hB_P_le i hik z) (norm_nonneg _) (norm_nonneg _))
  let ρ := |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖
  have hρ_nn : 0 ≤ ρ := by positivity
  have hden_pos : 0 < (1 + (2 : ℝ) ^ j * ρ) ^ M := by positivity
  let Bg : ℝ := L_norm ^ k * (4 ^ M : ℝ) * D_sch * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) /
    (1 + (2 : ℝ) ^ j * ρ) ^ M
  have hgj_jet : jetMaxNorm gj z k ≤ C_jet * Bg := by
    refine hC_jet gj z (hgj_smooth.of_le (by simp)).contDiffAt Bg (by positivity) fun m hmk ↦ ?_
    let T : Spacetime d n →L[ℝ] InitSpace d n := ((2 : ℝ) ^ j) • initProjCLM d n
    have hT_norm : ‖T‖ ≤ (2 : ℝ) ^ j * L_norm := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
    have hcomp :=
      T.norm_iteratedFDeriv_comp_right_le φ.smooth' z (i := m) (by exact_mod_cast le_top)
    have hm_pow : ‖T‖ ^ m ≤ L_norm ^ k * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) := by
      have h1 : ‖T‖ ^ m ≤ ((2 : ℝ) ^ j * L_norm) ^ m :=
        pow_le_pow_left₀ (norm_nonneg T) hT_norm m
      have hL : L_norm ^ m ≤ L_norm ^ k := pow_le_pow_right₀ (le_max_left 1 _) hmk
      have hz2 : ((2 : ℝ) ^ j) ^ m ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by
        rcases le_or_gt 0 j with hj0 | hjneg
        · have hle : (m : ℤ) * j ≤ (k : ℤ) * j :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hj0
          calc ((2 : ℝ) ^ j) ^ m = (2 : ℝ) ^ ((m : ℤ) * j) := by rw [← zpow_natCast, zpow_mul']
            _ ≤ (2 : ℝ) ^ ((k : ℤ) * j) := zpow_le_zpow_right₀ (by norm_num) hle
            _ ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by linarith
        · have hle : (m : ℤ) * j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hjneg.le
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℤ) * j) := by positivity
          calc ((2 : ℝ) ^ j) ^ m = (2 : ℝ) ^ ((m : ℤ) * j) := by rw [← zpow_natCast, zpow_mul']
            _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
            _ = 1 := zpow_zero 2
            _ ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by linarith
      calc ‖T‖ ^ m ≤ ((2 : ℝ) ^ j) ^ m * L_norm ^ m := by rw [← mul_pow]; exact h1
        _ ≤ (1 + (2 : ℝ) ^ ((k : ℤ) * j)) * L_norm ^ k :=
          mul_le_mul hz2 hL (by positivity) (by positivity)
        _ = L_norm ^ k * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) := mul_comm _ _
    let x := T z
    have hρ_le : ρ ≤ 2 * ‖initProjCLM d n z‖ := by
      have hsq : ‖initProjCLM d n z‖ ^ 2 =
          |upsilon0 z| ^ 2 + ‖tailCoords (fstX z)‖ ^ 2 + ‖tailCoords (sndY z)‖ ^ 2 := by
        dsimp [initProjCLM]
        rw [norm_sq_initSpace_eq, initS_mkInit, initBarX_mkInit, initBarY_mkInit, sq_abs]
      have hcs : ρ ^ 2 ≤ 4 * ‖initProjCLM d n z‖ ^ 2 := by
        rw [hsq]; dsimp [ρ]
        nlinarith [sq_nonneg (|upsilon0 z| - ‖tailCoords (fstX z)‖),
          sq_nonneg (|upsilon0 z| - ‖tailCoords (sndY z)‖),
          sq_nonneg (‖tailCoords (fstX z)‖ - ‖tailCoords (sndY z)‖), abs_nonneg (upsilon0 z)]
      nlinarith [norm_nonneg (initProjCLM d n z)]
    have hx_den : (1 + (2 : ℝ) ^ j * ρ) ^ M ≤ (4 ^ M : ℝ) * (1 + ‖x‖ ^ M) := by
      have hx_norm : (2 : ℝ) ^ j * ‖initProjCLM d n z‖ = ‖x‖ := by
        have hxdef : x = ((2 : ℝ) ^ j) • initProjCLM d n z := rfl
        rw [hxdef, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h2x : 1 + (2 : ℝ) ^ j * ρ ≤ 1 + 2 * ‖x‖ := by
        have := mul_le_mul_of_nonneg_left hρ_le (show (0 : ℝ) ≤ (2 : ℝ) ^ j by positivity)
        linarith [hx_norm]
      have h4 : (1 + 2 * ‖x‖) ^ M ≤ (4 ^ M : ℝ) * (1 + ‖x‖ ^ M) := by
        rcases le_or_gt ‖x‖ 1 with hx1 | hx1
        · calc (1 + 2 * ‖x‖) ^ M ≤ (4 : ℝ) ^ M :=
              pow_le_pow_left₀ (by positivity) (by linarith) M
            _ ≤ (4 ^ M : ℝ) * (1 + ‖x‖ ^ M) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) M])
        · calc (1 + 2 * ‖x‖) ^ M ≤ (4 * ‖x‖) ^ M :=
              pow_le_pow_left₀ (by positivity) (by linarith) M
            _ = (4 ^ M : ℝ) * ‖x‖ ^ M := mul_pow 4 ‖x‖ M
            _ ≤ (4 ^ M : ℝ) * (1 + ‖x‖ ^ M) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (pow_le_pow_left₀ (by positivity) h2x M).trans h4
    have hφ_bound : ‖iteratedFDeriv ℝ m φ x‖ ≤
        (4 ^ M : ℝ) * D_sch / (1 + (2 : ℝ) ^ j * ρ) ^ M := by
      rw [le_div_iff₀ hden_pos]
      calc ‖iteratedFDeriv ℝ m φ x‖ * (1 + (2 : ℝ) ^ j * ρ) ^ M
          ≤ ‖iteratedFDeriv ℝ m φ x‖ * ((4 ^ M : ℝ) * (1 + ‖x‖ ^ M)) :=
            mul_le_mul_of_nonneg_left hx_den (norm_nonneg _)
        _ = (4 ^ M : ℝ) * ((1 + ‖x‖ ^ M) * ‖iteratedFDeriv ℝ m φ x‖) := by ring
        _ ≤ (4 ^ M : ℝ) * D_sch :=
            mul_le_mul_of_nonneg_left (hD_sch_le m hmk x) (by positivity)
    calc ‖iteratedFDeriv ℝ m gj z‖
        ≤ ‖iteratedFDeriv ℝ m φ x‖ * ‖T‖ ^ m := hcomp
      _ ≤ ((4 ^ M : ℝ) * D_sch / (1 + (2 : ℝ) ^ j * ρ) ^ M) *
            (L_norm ^ k * (1 + (2 : ℝ) ^ ((k : ℤ) * j))) :=
          mul_le_mul hφ_bound hm_pow (by positivity) (by positivity)
      _ = Bg := by dsimp [Bg]; ring
  have hfun_eq : dyadicAmp v₀ χTil β j = fun w ↦ Ptil w * gj w := by
    ext w; exact dyadicAmp_eq_factored v₀ χTil β j w
  rw [hfun_eq]
  calc jetMaxNorm (fun w ↦ Ptil w * gj w) z k
      ≤ C_mul * jetMaxNorm Ptil z k * jetMaxNorm gj z k :=
        hC_mul Ptil gj z hPtil_at.1 (hgj_smooth.of_le (by simp)).contDiffAt
    _ ≤ C_mul * (2 * Real.pi * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) * (C_jet * B_P)) *
          (C_jet * Bg) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hPtil_at.2 hC_mul_nn) hgj_jet
          (jetMaxNorm_nonneg _ _) (by positivity)
    _ = C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) /
          (1 + (2 : ℝ) ^ j * ρ) ^ M := by dsimp [C, Bg]; ring

private theorem one_add_zpow_mul_le (k : ℕ) (j : ℤ) :
    1 + (2 : ℝ) ^ ((k : ℤ) * j) ≤ 2 * (1 + (2 : ℝ) ^ j) ^ k := by
  have ha_pos : 0 < (2 : ℝ) ^ j := by positivity
  have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ j) ^ k := one_le_pow₀ (by linarith)
  have h2 : (2 : ℝ) ^ ((k : ℤ) * j) ≤ (1 + (2 : ℝ) ^ j) ^ k := by
    rw [zpow_mul', zpow_natCast]
    exact pow_le_pow_left₀ ha_pos.le (by linarith) k
  linarith

/-- Compact-subset $k$-jet bound on $a^\beta_j$ away from $\mathcal{C}_1$. -/
theorem jetMaxNorm_dyadicAmp_le_of_compact {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    {K : Set (Spacetime d n)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0)
    (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, upsilon0 z ≠ 0 → ∀ j : ℤ,
      jetMaxNorm (dyadicAmp v₀ χTil β j) z k ≤
        C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M := by
  by_cases hKne : K.Nonempty
  · let ρ : Spacetime d n → ℝ := fun z ↦
      |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖
    have hρ_cont : Continuous ρ := by
      have h1 : ρ = fun z ↦
          |upsilon0 z| + ‖(tailCoordsCLM d).comp (fstXCLM d n) z‖ +
            ‖(tailCoordsCLM n).comp (sndYCLM d n) z‖ := by
        ext z; simp [ρ]
      rw [h1]
      exact (contDiff_upsilon0.continuous.abs.add
        ((tailCoordsCLM d).comp (fstXCLM d n)).continuous.norm).add
        ((tailCoordsCLM n).comp (sndYCLM d n)).continuous.norm
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK.exists_isMinOn hKne hρ_cont.continuousOn
    have hε_pos : 0 < ρ z₀ :=
      lt_of_le_of_ne (by dsimp [ρ]; positivity) (hsep z₀ hz₀_mem).symm
    let δ : ℝ := min 1 (ρ z₀)
    have hδ_pos : 0 < δ := lt_min one_pos hε_pos
    obtain ⟨C₃, hC₃_nn, hC₃⟩ := lemma3_jetMaxNorm_dyadicAmp_le v₀ hχ β k (M + k)
    refine ⟨2 * C₃ / δ ^ (M + k), by positivity, fun z hzK hz0 j ↦ ?_⟩
    have hδ_le : δ ≤ ρ z := (min_le_right 1 (ρ z₀)).trans (hz₀_min hzK)
    have hδ1 : δ ≤ 1 := min_le_left 1 (ρ z₀)
    have hden : δ ^ (M + k) * (1 + (2 : ℝ) ^ j) ^ (M + k) ≤
        (1 + (2 : ℝ) ^ j * ρ z) ^ (M + k) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (M + k)
      have hmul : δ * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j * ρ z := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hδ_le (by positivity)
      linarith
    have hstep := hC₃ z hz0 j
    have hnum := one_add_zpow_mul_le k j
    calc jetMaxNorm (dyadicAmp v₀ χTil β j) z k
        ≤ C₃ * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) *
            (2 * (1 + (2 : ℝ) ^ j) ^ k) /
            (δ ^ (M + k) * (1 + (2 : ℝ) ^ j) ^ (M + k)) := by
          refine (hstep.trans (div_le_div_of_nonneg_left ?_ (by positivity) hden)).trans ?_
          · exact mul_nonneg (mul_nonneg hC₃_nn (by positivity)) (by positivity)
          · refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hnum (mul_nonneg hC₃_nn (by positivity))
      _ = (2 * C₃ / δ ^ (M + k)) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) /
            (1 + (2 : ℝ) ^ j) ^ M := by
          have hpos_a : (1 + (2 : ℝ) ^ j) ^ k ≠ 0 := by positivity
          rw [pow_add (1 + (2 : ℝ) ^ j) M k]
          field_simp [hδ_pos.ne', hpos_a]
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun z hz ↦ False.elim (by simp [hKne] at hz)⟩

/-- Convenience specialization of `jetMaxNorm_dyadicAmp_le_of_compact` for compact
$K \subseteq \mathcal{C} \setminus \mathcal{C}_1$. -/
theorem jetMaxNorm_dyadicAmp_le_of_compact_cone {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    {K : Set (Spacetime d n)} (hK : IsCompact K) (hsub : K ⊆ coneC d n \ coneC1 d n) (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, upsilon0 z ≠ 0 → ∀ j : ℤ,
      jetMaxNorm (dyadicAmp v₀ χTil β j) z k ≤
        C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M :=
  jetMaxNorm_dyadicAmp_le_of_compact v₀ hχ β hK
    (fun _ hz ↦ mt (mem_coneC1_iff_coneC_and_sum_zero (hsub hz).1).mpr (hsub hz).2) k M

private theorem iteratedDeriv_exp_I_mul_ofReal (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) t =
      Complex.I ^ m * Complex.exp (Complex.I * (t : ℂ)) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) =
        fun s : ℝ ↦ Complex.I ^ m * Complex.exp (Complex.I * (s : ℂ)) := funext ih
    rw [hfun]
    have hderiv : HasDerivAt (fun s : ℝ ↦ Complex.I ^ m * Complex.exp (Complex.I * (s : ℂ)))
        (Complex.I ^ m * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      exact (hlin.cexp).const_mul (Complex.I ^ m)
    rw [hderiv.deriv, pow_succ]
    ring

/-- Compact-subset $k$-jet bound on the shifted amplitude $b^\beta_j$ away from $\mathcal{C}_1$. -/
theorem jetMaxNorm_shiftedDyadicAmp_le_of_compact {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    {K : Set (Spacetime d n)} (hK : IsCompact K)
    (hsep : ∀ z ∈ K, |upsilon0 z| + ‖tailCoords (fstX z)‖ + ‖tailCoords (sndY z)‖ ≠ 0)
    {R : ℝ} (hR : 0 ≤ R) (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
      ∀ z ∈ K, upsilon0 z ≠ 0 → ∀ j : ℤ,
        jetMaxNorm (shiftedDyadicAmp v₀ χTil β X Y j) z k ≤
          C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M := by
  let mDim := (d + 1) + (n + 1)
  obtain ⟨C_mul, hC_mul_nn, hC_mul⟩ := jetMaxNorm_mul_le mDim k
  obtain ⟨C_jet, hC_jet_nn, hC_jet⟩ := jetMaxNorm_le_const_mul_iteratedFDeriv mDim k
  obtain ⟨C_a, hC_a_nn, hC_a⟩ := jetMaxNorm_dyadicAmp_le_of_compact v₀ hχ β hK hsep k (M + k)
  let R1 : ℝ := max 1 R
  refine ⟨2 * C_mul * C_a * C_jet * R1 ^ k, by positivity, fun X Y hXY z hzK hz0 j ↦ ?_⟩
  let L : Spacetime d n →L[ℝ] ℝ :=
    ((2 : ℝ) ^ j) • ((innerSL ℝ X).comp (fstXCLM d n) - (innerSL ℝ Y).comp (sndYCLM d n))
  have hL_norm : ‖L‖ ≤ (2 : ℝ) ^ j * R := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hfw : ‖fstX w‖ ≤ ‖w‖ := by
      have hsq := norm_sq_spacetime_eq w
      nlinarith [norm_nonneg (fstX w), norm_nonneg (sndY w), norm_nonneg w]
    have hsw : ‖sndY w‖ ≤ ‖w‖ := by
      have hsq := norm_sq_spacetime_eq w
      nlinarith [norm_nonneg (fstX w), norm_nonneg (sndY w), norm_nonneg w]
    have hsub : |⟪X, fstX w⟫_ℝ - ⟪Y, sndY w⟫_ℝ| ≤ R * ‖w‖ := by
      calc |⟪X, fstX w⟫_ℝ - ⟪Y, sndY w⟫_ℝ|
          ≤ |⟪X, fstX w⟫_ℝ| + |⟪Y, sndY w⟫_ℝ| := abs_sub _ _
        _ ≤ ‖X‖ * ‖fstX w‖ + ‖Y‖ * ‖sndY w‖ :=
            add_le_add (abs_real_inner_le_norm X (fstX w)) (abs_real_inner_le_norm Y (sndY w))
        _ ≤ ‖X‖ * ‖w‖ + ‖Y‖ * ‖w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hfw (norm_nonneg X))
              (mul_le_mul_of_nonneg_left hsw (norm_nonneg Y))
        _ = (‖X‖ + ‖Y‖) * ‖w‖ := (add_mul _ _ _).symm
        _ ≤ R * ‖w‖ := mul_le_mul_of_nonneg_right hXY (norm_nonneg w)
    have hLw : L w = (2 : ℝ) ^ j * (⟪X, fstX w⟫_ℝ - ⟪Y, sndY w⟫_ℝ) := by simp [L]
    rw [hLw, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ j * |⟪X, fstX w⟫_ℝ - ⟪Y, sndY w⟫_ℝ|
        ≤ (2 : ℝ) ^ j * (R * ‖w‖) := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = ((2 : ℝ) ^ j * R) * ‖w‖ := (mul_assoc _ _ _).symm
  let e1 : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have he1_smooth : ContDiff ℝ ∞ e1 :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  let E : Spacetime d n → ℂ := e1 ∘ L
  have hE_smooth : ContDiff ℝ ∞ E := he1_smooth.comp L.contDiff
  have hE_jet : jetMaxNorm E z k ≤ C_jet * R1 ^ k * (1 + (2 : ℝ) ^ ((k : ℤ) * j)) := by
    refine hC_jet E z (hE_smooth.of_le (by simp)).contDiffAt
      (R1 ^ k * (1 + (2 : ℝ) ^ ((k : ℤ) * j))) (by positivity) (fun m hmk ↦ ?_)
      |>.trans_eq (by ring)
    have hcomp :=
      L.norm_iteratedFDeriv_comp_right_le he1_smooth z (i := m) (by exact_mod_cast le_top)
    have he1_norm : ‖iteratedFDeriv ℝ m e1 (L z)‖ = 1 := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_I_mul_ofReal,
        norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_exp_I_mul_ofReal]
    rw [he1_norm, one_mul] at hcomp
    have hpow : ‖L‖ ^ m ≤ ((2 : ℝ) ^ j) ^ m * R1 ^ k := by
      have h1 : ‖L‖ ^ m ≤ ((2 : ℝ) ^ j * R) ^ m := pow_le_pow_left₀ (norm_nonneg L) hL_norm m
      have hR_le : R ^ m ≤ R1 ^ k :=
        (pow_le_pow_left₀ hR (le_max_right 1 R) m).trans
          (pow_le_pow_right₀ (le_max_left 1 R) hmk)
      calc ‖L‖ ^ m ≤ ((2 : ℝ) ^ j) ^ m * R ^ m := by rw [← mul_pow]; exact h1
        _ ≤ ((2 : ℝ) ^ j) ^ m * R1 ^ k := mul_le_mul_of_nonneg_left hR_le (by positivity)
    have hz2 : ((2 : ℝ) ^ j) ^ m ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by
      rcases le_or_gt 0 j with hj0 | hjneg
      · have hle : (m : ℤ) * j ≤ (k : ℤ) * j :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hj0
        calc ((2 : ℝ) ^ j) ^ m = (2 : ℝ) ^ ((m : ℤ) * j) := by rw [← zpow_natCast, zpow_mul']
          _ ≤ (2 : ℝ) ^ ((k : ℤ) * j) := zpow_le_zpow_right₀ (by norm_num) hle
          _ ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by linarith
      · have hle : (m : ℤ) * j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hjneg.le
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℤ) * j) := by positivity
        calc ((2 : ℝ) ^ j) ^ m = (2 : ℝ) ^ ((m : ℤ) * j) := by rw [← zpow_natCast, zpow_mul']
          _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
          _ = 1 := zpow_zero 2
          _ ≤ 1 + (2 : ℝ) ^ ((k : ℤ) * j) := by linarith
    exact hcomp.trans (hpow.trans ((mul_le_mul_of_nonneg_right hz2 (by positivity)).trans_eq
      (mul_comm _ _)))
  have had_at : ContDiffAt ℝ k (dyadicAmp v₀ χTil β j) z :=
    ((contDiffOn_dyadicAmp v₀ hχ β j).contDiffAt
      ((isOpen_ne.preimage contDiff_upsilon0.continuous).mem_nhds hz0)).of_le (by simp)
  have hfun_eq : shiftedDyadicAmp v₀ χTil β X Y j = fun w ↦ dyadicAmp v₀ χTil β j w * E w := by
    ext w; simp [shiftedDyadicAmp_def, E, e1, L]
  rw [hfun_eq]
  have ha_step := hC_a z hzK hz0 j
  have hnum := one_add_zpow_mul_le k j
  calc jetMaxNorm (fun w ↦ dyadicAmp v₀ χTil β j w * E w) z k
      ≤ C_mul * jetMaxNorm (dyadicAmp v₀ χTil β j) z k * jetMaxNorm E z k :=
        hC_mul _ E z had_at (hE_smooth.of_le (by simp)).contDiffAt
    _ ≤ C_mul * (C_a * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ (M + k)) *
          (C_jet * R1 ^ k * (2 * (1 + (2 : ℝ) ^ j) ^ k)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ha_step hC_mul_nn)
          (hE_jet.trans (mul_le_mul_of_nonneg_left hnum (by positivity)))
          (jetMaxNorm_nonneg _ _) (by positivity)
    _ = (2 * C_mul * C_a * C_jet * R1 ^ k) * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) /
          (1 + (2 : ℝ) ^ j) ^ M := by
        have hpos_a : (1 + (2 : ℝ) ^ j) ^ k ≠ 0 := by positivity
        rw [pow_add (1 + (2 : ℝ) ^ j) M k]
        field_simp [hpos_a]

/-- Convenience specialization of `jetMaxNorm_shiftedDyadicAmp_le_of_compact` for compact
$K \subseteq \mathcal{C} \setminus \mathcal{C}_1$. -/
theorem jetMaxNorm_shiftedDyadicAmp_le_of_compact_cone {d n : ℕ} (v₀ : 𝓢(InitSpace d n, ℂ))
    {χTil : ℝ → ℝ} (hχ : IsDyadicCutoff χTil) (β : MultiIndex ((d + 1) + (n + 1)))
    {K : Set (Spacetime d n)} (hK : IsCompact K) (hsub : K ⊆ coneC d n \ coneC1 d n)
    {R : ℝ} (hR : 0 ≤ R) (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : SpaceX d) (Y : SpaceY n), ‖X‖ + ‖Y‖ ≤ R →
      ∀ z ∈ K, upsilon0 z ≠ 0 → ∀ j : ℤ,
        jetMaxNorm (shiftedDyadicAmp v₀ χTil β X Y j) z k ≤
          C * (2 : ℝ) ^ (((1 + β.degree : ℕ) : ℤ) * j) / (1 + (2 : ℝ) ^ j) ^ M :=
  jetMaxNorm_shiftedDyadicAmp_le_of_compact v₀ hχ β hK
    (fun _ hz ↦ mt (mem_coneC1_iff_coneC_and_sum_zero (hsub hz).1).mpr (hsub hz).2) hR k M

/-! ### 6. Global Smooth Compactly Supported Extension of `IsSmoothConeCutoff` -/

/-- Ambient $C_c^\infty(U \setminus \{0\})$ extension of any smooth cone cutoff
$\varkappa \in C_0^\infty(V)$ on $V = \mathcal{C} \cap U$. -/
theorem exists_ambient_extension_of_isSmoothConeCutoff {d n : ℕ}
    {V U : Set (Spacetime d n)} {κ : Spacetime d n → ℂ}
    (hU : IsOpen U) (hV : V = coneC d n ∩ U) (hκ : IsSmoothConeCutoff V κ) :
    ∃ F : Spacetime d n → ℂ,
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U \ {0} ∧ EqOn κ F (coneC d n) := by
  let K : Set (Spacetime d n) := Subtype.val '' tsupport (fun z : coneC d n ↦ κ z.1)
  have hK : IsCompact K := hκ.hasCompactSupport_on_cone.image continuous_subtype_val
  have hKU0 : K ⊆ U \ {0} := by
    intro z hz
    have hzV : z ∈ coneC d n ∩ U := hV ▸ hκ.tsupport_subset hz
    exact ⟨hzV.2, (mem_coneC_iff.mp hzV.1).1⟩
  have hU0_open : IsOpen (U \ {0}) := hU.sdiff isClosed_singleton
  have hloc : ∀ x : K, ∃ (W : Set (Spacetime d n)) (Fx : Spacetime d n → ℂ)
      (φx : Spacetime d n → ℝ),
      IsOpen W ∧ ContDiffOn ℝ ∞ Fx W ∧ EqOn κ Fx (coneC d n ∩ W) ∧
      tsupport φx ⊆ W ∩ (U \ {0}) ∧ HasCompactSupport φx ∧ ContDiff ℝ ∞ φx ∧
      (∀ z, 0 ≤ φx z) ∧ φx x.1 = 1 := by
    intro x
    have hxC : x.1 ∈ coneC d n := (hV ▸ hκ.tsupport_subset x.2).1
    obtain ⟨W, hW_open, hxW, Fx, hFx_smooth, hFx_eq⟩ := hκ.smooth_on_cone x.1 hxC
    have hnhds : W ∩ (U \ {0}) ∈ 𝓝 x.1 :=
      (hW_open.inter hU0_open).mem_nhds ⟨hxW, hKU0 x.2⟩
    obtain ⟨φx, hφ_tsupp, hφ_cpt, hφ_smooth, hφ_range, hφ_one⟩ :=
      exists_contDiff_tsupport_subset (s := W ∩ (U \ {0})) (x := x.1) (n := (⊤ : ℕ∞)) hnhds
    exact ⟨W, Fx, φx, hW_open, hFx_smooth, hFx_eq, hφ_tsupp, hφ_cpt, hφ_smooth,
      fun z ↦ (hφ_range (mem_range_self z)).1, hφ_one⟩
  choose W_fn F_fn φ_fn hW_open hF_smooth hF_eq hφ_tsupp _ hφ_smooth hφ_nn hφ_one using hloc
  let U_fn : K → Set (Spacetime d n) := fun x ↦ {z | 0 < φ_fn x z}
  have hU_fn_open : ∀ x : K, IsOpen (U_fn x) :=
    fun x ↦ isOpen_lt continuous_const (hφ_smooth x).continuous
  have hcov : K ⊆ ⋃ x : K, U_fn x := fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, by dsimp [U_fn]; rw [hφ_one ⟨z, hz⟩]; exact zero_lt_one⟩
  obtain ⟨I, hI_cov⟩ := hK.elim_finite_subcover U_fn hU_fn_open hcov
  let Ω : Set (Spacetime d n) := ⋃ x ∈ I, U_fn x
  have hΩ_open : IsOpen Ω := isOpen_biUnion fun x _ ↦ hU_fn_open x
  let S : Spacetime d n → ℝ := fun z ↦ ∑ x ∈ I, φ_fn x z
  have hS_smooth : ContDiff ℝ ∞ S := ContDiff.sum fun x _ ↦ hφ_smooth x
  have hS_pos : ∀ z ∈ Ω, 0 < S z := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, hxI, hzx⟩
    exact Finset.sum_pos' (fun y _ ↦ hφ_nn y z) ⟨x, hxI, hzx⟩
  have hS_inv : ContDiffOn ℝ ∞ (fun z ↦ (S z)⁻¹) Ω :=
    hS_smooth.contDiffOn.inv fun z hz ↦ (hS_pos z hz).ne'
  obtain ⟨ψ₀, hψ₀_smooth, -, hψ₀_one, hψ₀_cpt, hψ₀_tsupp⟩ :=
    hK.exists_contDiff_cutoff hΩ_open hI_cov
  let η₀ : Spacetime d n → ℝ := fun z ↦ ψ₀ z • (S z)⁻¹
  have hη₀_smooth : ContDiff ℝ ∞ η₀ :=
    hS_inv.contDiff_smul_of_tsupport_subset hΩ_open hψ₀_smooth.contDiffOn hψ₀_tsupp
  have hη₀_cpt : HasCompactSupport η₀ := hψ₀_cpt.mul_right
  let g_fn : K → Spacetime d n → ℂ := fun x z ↦ φ_fn x z • F_fn x z
  have hg_smooth : ∀ x : K, ContDiff ℝ ∞ (g_fn x) := fun x ↦
    ((hF_smooth x).mono inter_subset_left).contDiff_smul_of_tsupport_subset
      ((hW_open x).inter hU0_open) (hφ_smooth x).contDiffOn (hφ_tsupp x)
  let F : Spacetime d n → ℂ := fun z ↦ η₀ z • ∑ x ∈ I, g_fn x z
  refine ⟨F, hη₀_smooth.smul (ContDiff.sum fun x _ ↦ hg_smooth x), hη₀_cpt.smul_right, ?_, ?_⟩
  · have hsupp_sub : Function.support F ⊆ tsupport ψ₀ := by
      intro z hz
      refine subset_tsupport ψ₀ fun h0 ↦ hz ?_
      simp [F, η₀, h0]
    have htsupp_sub : tsupport F ⊆ tsupport ψ₀ :=
      closure_minimal hsupp_sub (isClosed_tsupport ψ₀)
    refine htsupp_sub.trans (hψ₀_tsupp.trans fun z hz ↦ ?_)
    rcases mem_iUnion₂.mp hz with ⟨x, _, hzx⟩
    have hz_supp : z ∈ tsupport (φ_fn x) :=
      subset_tsupport (φ_fn x) (ne_of_gt hzx)
    exact (hφ_tsupp x hz_supp).2
  · intro z hzC
    have hsum_eq : ∑ x ∈ I, g_fn x z = S z • κ z := by
      dsimp [S, g_fn]
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hφ0 : φ_fn x z = 0
      · simp [hφ0]
      · have hzW : z ∈ W_fn x := (hφ_tsupp x (subset_tsupport (φ_fn x) hφ0)).1
        rw [← hF_eq x ⟨hzC, hzW⟩]
    change κ z = η₀ z • ∑ x ∈ I, g_fn x z
    rw [hsum_eq, smul_smul]
    change κ z = ((η₀ z * S z : ℝ) : ℂ) * κ z
    by_cases hzK : z ∈ K
    · have hψ1 : ψ₀ z = 1 := interior_subset (hψ₀_one hzK)
      have hSne : S z ≠ 0 := (hS_pos z (hI_cov hzK)).ne'
      simp [η₀, hψ1, hSne]
    · have hκ0 : κ z = 0 := by
        by_contra hne
        exact hzK ⟨⟨z, hzC⟩, subset_tsupport _ hne, rfl⟩
      simp [hκ0]

end Papers.arxiv_2605_05839

end
