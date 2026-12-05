module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jongha Lee, Suhwan Lee, Jae Won Lee,
   "Rigidity of Euclidean Minimal Hypersurfaces under Nonuniform Diagonal Dilations",
   arXiv:2609.00668, https://arxiv.org/abs/2609.00668. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00668.DiagonalDilation

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Pair-Coefficient Separation, Flatness Recovery, and Affine Hyperplane Rigidity

This module establishes the Chebyshev exponential-sum root bound, finite and accumulation-point
separation of pair coefficients under pair-sum nonresonance, the dimension-reduction recovery of
vanishing second fundamental form without coordinate-normal assumptions, and the local affine
hyperplane characterization of flat connected hypersurfaces, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_00668.eq_zero_of_sum_exp_neg_mul_eq_zero`,
  `Papers.arxiv_2609_00668.card_filter_sum_exp_neg_mul_eq_zero_le`: Rolle-induction root bound for
  real exponential sums with strictly monotone exponents.
- `Papers.arxiv_2609_00668.lem_separation`, `Papers.arxiv_2609_00668.cor_accumulation`,
  `Papers.arxiv_2609_00668.cor_accumulation_Ioi`: finite (`\binom{n}{2}` parameters) and
  accumulation-point separation forcing all pair coefficients `pairCoeff F i j` to vanish along
  `S ∩ U`.
- `Papers.arxiv_2609_00668.dropCoord`, `Papers.arxiv_2609_00668.insertCoord`,
  `Papers.arxiv_2609_00668.graphDefiningFun`, `Papers.arxiv_2609_00668.rem_graph_pairCoeff`:
  coordinate deletion/insertion maps and local graph defining functions `x_m - h(\hat{x}_m)`
  with explicit coordinate Hessian and pair-coefficient formulas.
- `Papers.arxiv_2609_00668.lem_allcoeffflat`: Baire-category and dimension-reduction proof that
  simultaneous vanishing of all local pair coefficients forces `secondFundamentalFormVec S x = 0`
  everywhere on `S` (`2 ≤ n`).
- `Papers.arxiv_2609_00668.IsConnectedOpenInAffineHyperplane`,
  `Papers.arxiv_2609_00668.isConnectedOpenInAffineHyperplane_of_secondFundamentalFormVec_eq_zero`:
  characterization of connected embedded `C^2` hypersurfaces with identically vanishing second
  fundamental form as connected open subsets of affine hyperplanes.

## Source correspondence

- `\label{eq:expsum}`: `eq_zero_of_sum_exp_neg_mul_eq_zero`,
  `card_filter_sum_exp_neg_mul_eq_zero_le`.
- `\label{lem:separation}`: `lem_separation`.
- `\label{cor:accumulation}`: `cor_accumulation`, `cor_accumulation_Ioi`.
- `\label{rem:graph}`: `graphDefiningFun`, `rem_graph_pairCoeff`.
- `\label{lem:allcoeffflat}`: `lem_allcoeffflat`.
- `\label{thm:main}` (flatness-to-hyperplane step `(2) => (3)`):
  `IsConnectedOpenInAffineHyperplane`,
  `isConnectedOpenInAffineHyperplane_of_secondFundamentalFormVec_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Function Manifold Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2609_00668

/-! ### 1. Chebyshev root bound for real exponential sums -/

section ExponentialSums

private theorem hasDerivAt_exp_sum_shifted {k : ℕ} (μ a : Fin (k + 1) → ℝ) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ a 0 + ∑ j : Fin k, a j.succ * Real.exp (-(μ j.succ - μ 0) * t))
      (∑ j : Fin k, (-(μ j.succ - μ 0) * a j.succ) * Real.exp (-(μ j.succ - μ 0) * s)) s := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j : Fin k, a j.succ * Real.exp (-(μ j.succ - μ 0) * t))
      (∑ j : Fin k, (-(μ j.succ - μ 0) * a j.succ) * Real.exp (-(μ j.succ - μ 0) * s)) s := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -(μ j.succ - μ 0) * t) (-(μ j.succ - μ 0)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(μ j.succ - μ 0))
    have h1 : HasDerivAt (fun t : ℝ ↦ a j.succ * Real.exp (-(μ j.succ - μ 0) * t))
        (a j.succ * (Real.exp (-(μ j.succ - μ 0) * s) * -(μ j.succ - μ 0))) s :=
      ((Real.hasDerivAt_exp (-(μ j.succ - μ 0) * s)).comp s hlin).const_mul (a j.succ)
    exact h1.congr_deriv (by ring)
  simpa using hsum.const_add (a 0)

/-- **Chebyshev root bound for real exponential sums**: if `μ : Fin k → ℝ`
is strictly increasing (`StrictMono μ`) and `∑ i, a i * Real.exp (-μ i * s) = 0` at `k` or more
distinct real points, then `a i = 0` for all `i : Fin k`. -/
theorem eq_zero_of_sum_exp_neg_mul_eq_zero {k : ℕ} {μ a : Fin k → ℝ} (hμ : StrictMono μ)
    {S : Finset ℝ} (hcard : k ≤ S.card)
    (hzero : ∀ s ∈ S, (∑ i : Fin k, a i * Real.exp (-μ i * s)) = 0) :
    ∀ i : Fin k, a i = 0 := by
  induction k generalizing S with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ k ih =>
    by_cases ha0 : a 0 = 0
    · have ha_succ : ∀ j : Fin k, a j.succ = 0 := by
        refine ih (μ := fun j ↦ μ j.succ) (a := fun j ↦ a j.succ)
          (fun j₁ j₂ hj ↦ hμ (Fin.succ_lt_succ_iff.2 hj)) (Nat.le_of_succ_le hcard) ?_
        intro s hs
        have h0 := hzero s hs
        rw [Fin.sum_univ_succ, ha0, zero_mul, zero_add] at h0
        exact h0
      intro i
      refine Fin.cases ha0 ha_succ i
    · obtain ⟨S₀, hS₀S, hS₀card⟩ := Finset.exists_subset_card_eq hcard
      let sEmb : Fin (k + 1) ↪o ℝ := S₀.orderEmbOfFin hS₀card
      let g : ℝ → ℝ := fun t ↦ a 0 + ∑ j : Fin k, a j.succ * Real.exp (-(μ j.succ - μ 0) * t)
      have hg_eq_mul : ∀ t : ℝ, g t =
          Real.exp (μ 0 * t) * (∑ i : Fin (k + 1), a i * Real.exp (-μ i * t)) := by
        intro t
        have h0 : μ 0 * t + -μ 0 * t = 0 := by ring
        rw [Fin.sum_univ_succ, mul_add, ← mul_assoc, mul_comm (Real.exp (μ 0 * t)) (a 0),
          mul_assoc, ← Real.exp_add, h0, Real.exp_zero, mul_one, Finset.mul_sum]
        refine congrArg (a 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [← mul_assoc, mul_comm (Real.exp (μ 0 * t)) (a j.succ), mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hg_zero : ∀ m : Fin (k + 1), g (sEmb m) = 0 := by
        intro m
        rw [hg_eq_mul, hzero (sEmb m) (hS₀S (S₀.orderEmbOfFin_mem hS₀card m)), mul_zero]
      have hg_deriv : ∀ t : ℝ, deriv g t =
          ∑ j : Fin k, (-(μ j.succ - μ 0) * a j.succ) * Real.exp (-(μ j.succ - μ 0) * t) :=
        fun t ↦ (hasDerivAt_exp_sum_shifted μ a t).deriv
      have hg_cont : Continuous g := by
        unfold g
        fun_prop
      have hrolle : ∀ m : Fin k,
          ∃ c ∈ Set.Ioo (sEmb m.castSucc) (sEmb m.succ), deriv g c = 0 := by
        intro m
        have hlt : sEmb m.castSucc < sEmb m.succ := sEmb.lt_iff_lt.2 Fin.castSucc_lt_succ
        exact exists_deriv_eq_zero hlt hg_cont.continuousOn
          ((hg_zero m.castSucc).trans (hg_zero m.succ).symm)
      choose c hc_mem hc_deriv using hrolle
      have hc_strict : StrictMono c := by
        intro m₁ m₂ hm
        have hle : m₁.succ ≤ m₂.castSucc := Fin.succ_le_castSucc_iff.2 hm
        exact lt_of_lt_of_le (hc_mem m₁).2 (le_trans (sEmb.monotone hle) (le_of_lt (hc_mem m₂).1))
      let S' : Finset ℝ := Finset.univ.image c
      have hS'_card : k ≤ S'.card := by
        rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_univ,
          Fintype.card_fin]
      have hμ' : StrictMono (fun j : Fin k ↦ μ j.succ - μ 0) :=
        fun j₁ j₂ hj ↦ sub_lt_sub_right (hμ (Fin.succ_lt_succ_iff.2 hj)) (μ 0)
      have ha_deriv_zero := ih (μ := fun j : Fin k ↦ μ j.succ - μ 0)
        (a := fun j : Fin k ↦ -(μ j.succ - μ 0) * a j.succ) hμ' hS'_card
        (by
          intro t ht
          rcases Finset.mem_image.1 ht with ⟨m, _, rfl⟩
          rw [← hg_deriv]
          exact hc_deriv m)
      have ha_succ : ∀ j : Fin k, a j.succ = 0 := by
        intro j
        have hne : -(μ j.succ - μ 0) ≠ 0 :=
          neg_ne_zero.2 (sub_ne_zero.2 (hμ (Fin.succ_pos j)).ne')
        exact (mul_eq_zero.1 (ha_deriv_zero j)).resolve_left hne
      have hg0 := hg_zero 0
      simp only [g, ha_succ, zero_mul, Finset.sum_const_zero, add_zero] at hg0
      exact absurd hg0 ha0

/-- Contrapositive form of `eq_zero_of_sum_exp_neg_mul_eq_zero`: a nonzero exponential sum with
strictly increasing exponents vanishes at most `k - 1` times in any finite set `S : Finset ℝ`. -/
theorem card_filter_sum_exp_neg_mul_eq_zero_le {k : ℕ} {μ a : Fin k → ℝ} (hμ : StrictMono μ)
    (hne : ∃ i : Fin k, a i ≠ 0) (S : Finset ℝ) :
    (S.filter fun s ↦ (∑ i : Fin k, a i * Real.exp (-μ i * s)) = 0).card ≤ k - 1 := by
  by_contra hgt
  have hle : k ≤ (S.filter fun s ↦ (∑ i : Fin k, a i * Real.exp (-μ i * s)) = 0).card := by
    omega
  have hall := eq_zero_of_sum_exp_neg_mul_eq_zero hμ hle fun s hs ↦ (Finset.mem_filter.1 hs).2
  rcases hne with ⟨i, hi⟩
  exact hi (hall i)

end ExponentialSums

/-! ### 2. Finite and accumulation-point separation of pair coefficients -/

section CoefficientSeparation

/-- **Finite coefficient separation**: under pair-sum nonresonance of
`g`, if `diagDilation g t '' S` is Euclidean minimal for at least `n.choose 2` distinct positive
parameters `t ∈ T`, then `pairCoeff F i j x = 0` for every `x ∈ S ∩ U` and all `i j : Fin n`. -/
theorem lem_separation {n : ℕ} {g : Fin n → ℝ} (hg : IsPairSumNonresonant g)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {T : Finset ℝ} (hT_card : n.choose 2 ≤ T.card)
    (hT_pos : ∀ t ∈ T, 0 < t) (hT_min : ∀ t ∈ T, IsEuclideanMinimal (diagDilation g t '' S))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) (i j : Fin n) :
    pairCoeff F i j x = 0 := by
  suffices hlt : ∀ a b : Fin n, a < b → pairCoeff F a b x = 0 by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij
    · exact pairCoeff_self F i x
    · rw [pairCoeff_symm (hF.contDiffAt hx.2) j i]
      exact hlt j i hji
  intro a b hab
  let N : ℕ := n.choose 2
  let expFn : Fin n × Fin n → ℝ := fun p ↦ 2 * (g p.1 + g p.2)
  let Λ : Finset ℝ := (pairIndexSet n).image expFn
  have hΛ_card : Λ.card = N := by
    rw [Finset.card_image_of_injOn hg.injOn_two_mul_pairIndexSet, card_pairIndexSet]
  let μEmb : Fin N ↪o ℝ := Λ.orderEmbOfFin hΛ_card
  choose pOf hpOf_mem hpOf_eq using fun r : Fin N ↦
    Finset.mem_image.1 (Λ.orderEmbOfFin_mem hΛ_card r)
  have hpOf_inj : Function.Injective pOf := fun r₁ r₂ hr ↦ μEmb.injective <| by
    rw [← hpOf_eq r₁, ← hpOf_eq r₂, hr]
  have hpOf_image : Finset.univ.image pOf = pairIndexSet n := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rintro p hp; rcases Finset.mem_image.1 hp with ⟨r, _, rfl⟩; exact hpOf_mem r
    · rw [Finset.card_image_of_injective _ hpOf_inj, Finset.card_univ, Fintype.card_fin,
        card_pairIndexSet]
  let coeff : Fin N → ℝ := fun r ↦ pairCoeff F (pOf r).1 (pOf r).2 x
  have hSLog_card : N ≤ (T.image Real.log).card := by
    rw [Finset.card_image_of_injOn]
    · exact hT_card
    · exact fun t₁ ht₁ t₂ ht₂ ↦ Real.log_injOn_pos (hT_pos t₁ ht₁) (hT_pos t₂ ht₂)
  have hall_coeff : ∀ r : Fin N, coeff r = 0 := by
    refine eq_zero_of_sum_exp_neg_mul_eq_zero μEmb.strictMono hSLog_card ?_
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨t, htT, rfl⟩
    have ht : 0 < t := hT_pos t htT
    obtain ⟨hn, _, hmin_t⟩ := isEuclideanMinimal_iff.1 (hT_min t htT)
    have htx : diagDilation g t x ∈ (diagDilation g t '' S) ∩ (diagDilation g t '' U) :=
      ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    have hM0 : levelSetMinOp (transportedDefiningFun g t F) (diagDilation g t x) = 0 :=
      (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero hn (hF.transported g ht) htx).1
        (hmin_t (diagDilation g t x) htx.1)
    rw [prop_dilationidentity g ht (hF.contDiffAt hx.2), ← sum_pairIndexSet, ← hpOf_image,
      Finset.sum_image (fun r₁ _ r₂ _ h ↦ hpOf_inj h)] at hM0
    rw [← hM0]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hexp : Real.exp (-μEmb r * Real.log t) = t ^ (-2 * (g (pOf r).1 + g (pOf r).2)) := by
      rw [Real.rpow_def_of_pos ht, mul_comm, ← hpOf_eq r]; congr 1; dsimp [expFn]; ring
    rw [hexp, mul_comm]
  have hab_mem : (a, b) ∈ Finset.univ.image pOf := by
    rw [hpOf_image]; exact mem_pairIndexSet.2 hab
  rcases Finset.mem_image.1 hab_mem with ⟨r, _, hr⟩
  have hcr := hall_coeff r
  simp only [coeff, hr] at hcr
  exact hcr

/-- **Accumulation-point coefficient separation**: if `g` is
pair-sum nonresonant and `diagDilation g t '' S` is Euclidean minimal for every `t` in a subset
`E ⊆ (0, ∞)` having an accumulation point, then `pairCoeff F i j x = 0` for all `x ∈ S ∩ U` and
`i j : Fin n`. -/
theorem cor_accumulation {n : ℕ} {g : Fin n → ℝ} (hg : IsPairSumNonresonant g)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {E : Set ℝ} (hE_pos : E ⊆ Set.Ioi 0)
    (hE_acc : ∃ s : ℝ, AccPt s (𝓟 E))
    (hE_min : ∀ t ∈ E, IsEuclideanMinimal (diagDilation g t '' S))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) (i j : Fin n) :
    pairCoeff F i j x = 0 := by
  rcases hE_acc with ⟨s, hs⟩
  obtain ⟨T, hTE, hTcard⟩ := (Set.Infinite.of_accPt hs).exists_subset_card_eq (n.choose 2)
  exact lem_separation hg hF (le_of_eq hTcard.symm)
    (fun t ht ↦ hE_pos (hTE ht)) (fun t ht ↦ hE_min t (hTE ht)) hx i j

/-- **All-parameter coefficient separation** (`\label{cor:accumulation}`, second clause): if `g` is
pair-sum nonresonant and `diagDilation g t '' S` is Euclidean minimal for every `0 < t`, then
`pairCoeff F i j x = 0` for all `x ∈ S ∩ U` and `i j : Fin n`. -/
theorem cor_accumulation_Ioi {n : ℕ} {g : Fin n → ℝ} (hg : IsPairSumNonresonant g)
    {S U : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsRegularDefiningFunction S U F)
    (h_min : ∀ t : ℝ, 0 < t → IsEuclideanMinimal (diagDilation g t '' S))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S ∩ U) (i j : Fin n) :
    pairCoeff F i j x = 0 := by
  obtain ⟨T, hTIoi, hTcard⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_subset_card_eq (n.choose 2)
  exact lem_separation hg hF (le_of_eq hTcard.symm)
    (fun t ht ↦ hTIoi ht) (fun t ht ↦ h_min t (hTIoi ht)) hx i j

end CoefficientSeparation

/-! ### 3. Coordinate deletion/insertion and local graph defining functions -/

section GraphCoordinates

private theorem hessianBilin_comp_clm {m p : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin p))
    {f : EuclideanSpace ℝ (Fin p) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hf : ContDiffAt ℝ 2 f (L x)) (v w : EuclideanSpace ℝ (Fin m)) :
    hessianBilin (f ∘ L) x v w = hessianBilin f (L x) (L v) (L w) := by
  have hchain := TauCeti.fderiv_fderiv_comp_apply hf L.contDiff.contDiffAt v w
  have hf2_L : fderiv ℝ (fderiv ℝ L) x = 0 := by
    have h1 : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [h1]; simp
  rw [L.fderiv, hf2_L] at hchain
  simpa [hessianBilin_def] using hchain

private theorem apply_add_eq_on_ball {m : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : EuclideanSpace ℝ (Fin m) → G} {u₀ u : EuclideanSpace ℝ (Fin m)}
    {r : ℝ} (hr : 0 < r) (hu : u ∈ Metric.ball u₀ r)
    (hg_diff : ∀ z ∈ Metric.ball u₀ r, DifferentiableAt ℝ g z)
    (hg_dir : ∀ z ∈ Metric.ball u₀ r, fderiv ℝ g z (u - u₀) = 0) :
    g u = g u₀ := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u₀ + t • (u - u₀) ∈ Metric.ball u₀ r := by
    intro t ht
    have hconv := (convex_ball u₀ r) (Metric.mem_ball_self hr) hu
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert hconv using 1; module
  have heq := TauCeti.apply_add_eq_of_fderiv_apply_eq_zero (𝕂 := ℝ) (z := u₀) (v := u - u₀)
    (fun t ht ↦ hg_diff _ (hseg t ht)) (fun t ht ↦ hg_dir _ (hseg t ht))
  rwa [add_sub_cancel] at heq

/-- Orthogonal coordinate projection dropping the `m`-th coordinate of
`EuclideanSpace ℝ (Fin (k + 1))`. -/
def dropCoord {k : ℕ} (m : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ x (m.succAbove j)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }

@[simp, grind =]
theorem dropCoord_apply {k : ℕ} (m : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin k) :
    dropCoord m x j = x (m.succAbove j) := by
  simp [dropCoord]

@[simp, grind =]
theorem dropCoord_single_same {k : ℕ} (m : Fin (k + 1)) :
    dropCoord m (EuclideanSpace.single m 1) = 0 := by
  ext j
  simp [dropCoord_apply, EuclideanSpace.single, Fin.succAbove_ne]

@[simp, grind =]
theorem dropCoord_single_succAbove {k : ℕ} (m : Fin (k + 1)) (j : Fin k) :
    dropCoord m (EuclideanSpace.single (m.succAbove j) 1) = EuclideanSpace.single j 1 := by
  ext l
  simp only [dropCoord_apply, EuclideanSpace.single, PiLp.single_apply,
    (Fin.succAbove_right_injective (p := m)).eq_iff]

/-- Norm contraction `‖dropCoord m x‖ ≤ ‖x‖`. -/
theorem norm_dropCoord_le {k : ℕ} (m : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖dropCoord m x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [dropCoord_apply]
  have hinj : Function.Injective m.succAbove := Fin.succAbove_right_injective
  calc
    ∑ j : Fin k, x.ofLp (m.succAbove j) ^ 2
      = ∑ i ∈ Finset.univ.image m.succAbove, x.ofLp i ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    _ ≤ ∑ i : Fin (k + 1), x.ofLp i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- Coordinate insertion placing scalar `y : ℝ` at index `m` and `u : EuclideanSpace ℝ (Fin k)` at
the remaining indices `m.succAbove j`. -/
def insertCoord {k : ℕ} (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.insertNth m y u.ofLp)

@[simp, grind =]
theorem insertCoord_apply_same {k : ℕ} (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    insertCoord m u y m = y := by
  simp [insertCoord]

@[simp, grind =]
theorem insertCoord_apply_succAbove {k : ℕ} (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k))
    (y : ℝ) (j : Fin k) :
    insertCoord m u y (m.succAbove j) = u j := by
  simp [insertCoord]

@[simp, grind =]
theorem dropCoord_insertCoord {k : ℕ} (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    dropCoord m (insertCoord m u y) = u := by
  ext j
  simp [dropCoord_apply, insertCoord_apply_succAbove]

@[simp, grind =]
theorem insertCoord_dropCoord_apply {k : ℕ} (m : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    insertCoord m (dropCoord m x) (x m) = x := by
  ext i
  rcases eq_or_ne i m with rfl | hne
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    simp

theorem insertCoord_eq_add {k : ℕ} (m : Fin (k + 1)) (u : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    insertCoord m u y = insertCoord m u 0 + y • EuclideanSpace.single m 1 := by
  ext i
  rcases eq_or_ne i m with rfl | hne
  · simp [EuclideanSpace.single]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [EuclideanSpace.single, hne]

private def insertCoordZeroCLM {k : ℕ} (m : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ insertCoord m u 0
      map_add' := fun u₁ u₂ ↦ by
        ext i; rcases eq_or_ne i m with rfl | hne
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
      map_smul' := fun c u ↦ by
        ext i; rcases eq_or_ne i m with rfl | hne
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp }

theorem contDiff_insertCoord {k : ℕ} (m : Fin (k + 1)) :
    ContDiff ℝ ω (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ insertCoord m p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ insertCoord m p.1 p.2) =
      fun p ↦ insertCoordZeroCLM m p.1 + p.2 • EuclideanSpace.single m 1 :=
    funext fun p ↦ insertCoord_eq_add m p.1 p.2
  rw [heq]
  exact ((insertCoordZeroCLM m).contDiff.comp contDiff_fst).add
    (contDiff_snd.smul contDiff_const)

theorem norm_insertCoord_sub_insertCoord_same {k : ℕ} (m : Fin (k + 1))
    (u₁ u₂ : EuclideanSpace ℝ (Fin k)) (y : ℝ) :
    ‖insertCoord m u₁ y - insertCoord m u₂ y‖ = ‖u₁ - u₂‖ := by
  have h1 : dropCoord m (insertCoord m u₁ y - insertCoord m u₂ y) = u₁ - u₂ := by
    rw [map_sub, dropCoord_insertCoord, dropCoord_insertCoord]
  have h2 : insertCoord m (u₁ - u₂) 0 = insertCoord m u₁ y - insertCoord m u₂ y := by
    ext i; rcases eq_or_ne i m with rfl | hne
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
  refine le_antisymm ?_ ?_
  · rw [← h2]
    have hsq : ‖insertCoord m (u₁ - u₂) 0‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 := by
      have hsplit := Fin.sum_univ_succAbove (fun i ↦ (insertCoord m (u₁ - u₂) 0).ofLp i ^ 2) m
      dsimp only at hsplit
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, hsplit]
      simp [insertCoord]
    nlinarith [norm_nonneg (insertCoord m (u₁ - u₂) 0), norm_nonneg (u₁ - u₂)]
  · rw [← h1]
    exact norm_dropCoord_le m _

/-- Local graph defining function `F(x) = x_m - h(\hat{x}_m)`. -/
def graphDefiningFun {k : ℕ} (m : Fin (k + 1)) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  EuclideanSpace.proj m x - h (dropCoord m x)

theorem graphDefiningFun_def {k : ℕ} (m : Fin (k + 1)) (h : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    graphDefiningFun m h x = x m - h (dropCoord m x) := by rfl

theorem contDiffOn_graphDefiningFun {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {V : Set (EuclideanSpace ℝ (Fin k))}
    {O : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hh : ContDiffOn ℝ 2 h V)
    (hOV : MapsTo (dropCoord m) O V) :
    ContDiffOn ℝ 2 (graphDefiningFun m h) O :=
  (EuclideanSpace.proj m).contDiff.contDiffOn.sub (hh.comp (dropCoord m).contDiff.contDiffOn hOV)

theorem fderiv_graphDefiningFun_apply {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : DifferentiableAt ℝ h (dropCoord m x)) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    fderiv ℝ (graphDefiningFun m h) x v = v m - fderiv ℝ h (dropCoord m x) (dropCoord m v) := by
  have hcomp : HasFDerivAt (h ∘ dropCoord m)
      ((fderiv ℝ h (dropCoord m x)).comp (dropCoord m)) x :=
    hh.hasFDerivAt.comp x (dropCoord m).hasFDerivAt
  have hd : fderiv ℝ (graphDefiningFun m h) x =
      EuclideanSpace.proj m - (fderiv ℝ h (dropCoord m x)).comp (dropCoord m) :=
    ((EuclideanSpace.proj m).hasFDerivAt.sub hcomp).fderiv
  rw [hd]
  simp

@[simp, grind =]
theorem coordPartial_graphDefiningFun_same {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : DifferentiableAt ℝ h (dropCoord m x)) :
    coordPartial (graphDefiningFun m h) m x = 1 := by
  rw [coordPartial_def, fderiv_graphDefiningFun_apply m hh]
  simp [EuclideanSpace.single]

@[simp, grind =]
theorem coordPartial_graphDefiningFun_succAbove {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : DifferentiableAt ℝ h (dropCoord m x)) (a : Fin k) :
    coordPartial (graphDefiningFun m h) (m.succAbove a) x =
      -coordPartial h a (dropCoord m x) := by
  rw [coordPartial_def, fderiv_graphDefiningFun_apply m hh, dropCoord_single_succAbove,
    coordPartial_def]
  simp [EuclideanSpace.single, (Fin.succAbove_ne m a).symm]

theorem gradient_graphDefiningFun_ne_zero {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : DifferentiableAt ℝ h (dropCoord m x)) :
    gradient (graphDefiningFun m h) x ≠ 0 := by
  intro h0
  have h1 := coordPartial_graphDefiningFun_same m hh
  rw [coordPartial_eq_gradient_apply, h0] at h1
  simp at h1

theorem hessianBilin_graphDefiningFun_apply {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : ContDiffAt ℝ 2 h (dropCoord m x)) (v w : EuclideanSpace ℝ (Fin (k + 1))) :
    hessianBilin (graphDefiningFun m h) x v w =
      -hessianBilin h (dropCoord m x) (dropCoord m v) (dropCoord m w) := by
  have hev_diff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (h ∘ dropCoord m) z := by
    have hcd := (hh.comp x (dropCoord m).contDiff.contDiffAt).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    exact (hcd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hev_fd : fderiv ℝ (graphDefiningFun m h) =ᶠ[𝓝 x]
      fun z ↦ (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ) -
        fderiv ℝ (h ∘ dropCoord m) z := by
    filter_upwards [hev_diff] with z hz
    exact ((EuclideanSpace.proj m).hasFDerivAt.sub hz.hasFDerivAt).fderiv
  have hd_comp : DifferentiableAt ℝ (fderiv ℝ (h ∘ dropCoord m)) x :=
    ((hh.comp x (dropCoord m).contDiff.contDiffAt).fderiv_right (m := 1) le_rfl).differentiableAt
      (by norm_num)
  have hd2 : HasFDerivAt
      (fun z ↦ (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ) -
        fderiv ℝ (h ∘ dropCoord m) z)
      (0 - fderiv ℝ (fderiv ℝ (h ∘ dropCoord m)) x) x :=
    (hasFDerivAt_const
      (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ) x).sub hd_comp.hasFDerivAt
  rw [hessianBilin_def, hev_fd.fderiv_eq, hd2.fderiv, sub_apply, sub_apply, zero_apply,
    zero_apply, zero_sub, neg_inj, ← hessianBilin_def]
  exact hessianBilin_comp_clm (dropCoord m) hh v w

@[simp, grind =]
theorem coordHessian_graphDefiningFun_same_left {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : ContDiffAt ℝ 2 h (dropCoord m x)) (i : Fin (k + 1)) :
    coordHessian (graphDefiningFun m h) m i x = 0 := by
  rw [coordHessian_def, hessianBilin_graphDefiningFun_apply m hh]
  simp

@[simp, grind =]
theorem coordHessian_graphDefiningFun_same_right {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : ContDiffAt ℝ 2 h (dropCoord m x)) (i : Fin (k + 1)) :
    coordHessian (graphDefiningFun m h) i m x = 0 := by
  rw [coordHessian_def, hessianBilin_graphDefiningFun_apply m hh]
  simp

@[simp, grind =]
theorem coordHessian_graphDefiningFun_succAbove {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : ContDiffAt ℝ 2 h (dropCoord m x)) (a b : Fin k) :
    coordHessian (graphDefiningFun m h) (m.succAbove a) (m.succAbove b) x =
      -coordHessian h a b (dropCoord m x) := by
  rw [coordHessian_def, hessianBilin_graphDefiningFun_apply m hh, dropCoord_single_succAbove,
    dropCoord_single_succAbove, coordHessian_def]

/-- **Pair coefficients of a local graph defining function**: for
`F(x) = x_m - h(\hat{x}_m)`, `C_{m, m.succAbove a}[F] = -h_{aa}` and
`C_{m.succAbove a, m.succAbove b}[F] = -C_{ab}[h]`. -/
theorem rem_graph_pairCoeff {k : ℕ} (m : Fin (k + 1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hh : ContDiffAt ℝ 2 h (dropCoord m x)) :
    (∀ a : Fin k,
        pairCoeff (graphDefiningFun m h) m (m.succAbove a) x =
          -coordHessian h a a (dropCoord m x)) ∧
      (∀ a b : Fin k,
        pairCoeff (graphDefiningFun m h) (m.succAbove a) (m.succAbove b) x =
          -pairCoeff h a b (dropCoord m x)) := by
  have hh_diff : DifferentiableAt ℝ h (dropCoord m x) := hh.differentiableAt (by norm_num)
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_⟩
  · rw [pairCoeff_def, coordPartial_graphDefiningFun_same m hh_diff,
      coordPartial_graphDefiningFun_succAbove m hh_diff a,
      coordHessian_graphDefiningFun_same_left m hh m,
      coordHessian_graphDefiningFun_same_left m hh (m.succAbove a),
      coordHessian_graphDefiningFun_succAbove m hh a a]
    ring
  · rw [pairCoeff_def, coordPartial_graphDefiningFun_succAbove m hh_diff a,
      coordPartial_graphDefiningFun_succAbove m hh_diff b,
      coordHessian_graphDefiningFun_succAbove m hh a a,
      coordHessian_graphDefiningFun_succAbove m hh b b,
      coordHessian_graphDefiningFun_succAbove m hh a b, pairCoeff_def]
    ring

/-- Along a local graph `S ∩ O = {x ∈ O | x_m = h(\hat{x}_m)}`, vanishing of
`secondFundamentalFormVec` at `x = insertCoord m u (h u)` is equivalent to vanishing of
`hessianBilin h u`. -/
theorem secondFundamentalFormVec_eq_zero_iff_hessianBilin_graph_eq_zero {k : ℕ} (m : Fin (k + 1))
    {S O : Set (EuclideanSpace ℝ (Fin (k + 1)))} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin k))} (hV : IsOpen V) (hh : ContDiffOn ℝ 2 h V)
    (hReg : IsRegularDefiningFunction S O (graphDefiningFun m h))
    {u : EuclideanSpace ℝ (Fin k)} (huV : u ∈ V) (huO : insertCoord m u (h u) ∈ O) :
    secondFundamentalFormVec S (insertCoord m u (h u)) = 0 ↔ hessianBilin h u = 0 := by
  let x := insertCoord m u (h u)
  have hh_at : ContDiffAt ℝ 2 h u := hh.contDiffAt (hV.mem_nhds huV)
  have hh_diff : DifferentiableAt ℝ h u := hh_at.differentiableAt (by norm_num)
  have hxS : x ∈ S := (hReg.mem_iff_eq_zero huO).2 (by simp [graphDefiningFun_def])
  have hxSO : x ∈ S ∩ O := ⟨hxS, huO⟩
  have hux : dropCoord m x = u := dropCoord_insertCoord m u (h u)
  rw [secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero hReg hxSO]
  constructor
  · intro h0
    ext v₁ v₂
    let w₁ : EuclideanSpace ℝ (Fin (k + 1)) := insertCoord m v₁ (fderiv ℝ h u v₁)
    let w₂ : EuclideanSpace ℝ (Fin (k + 1)) := insertCoord m v₂ (fderiv ℝ h u v₂)
    have hw₁_mem : w₁ ∈ hypersurfaceTangentSpace S x := by
      rw [hypersurfaceTangentSpace_eq_ker_fderiv hReg hxSO, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, fderiv_graphDefiningFun_apply m (hux ▸ hh_diff)]
      simp [w₁, hux]
    have hw₂_mem : w₂ ∈ hypersurfaceTangentSpace S x := by
      rw [hypersurfaceTangentSpace_eq_ker_fderiv hReg hxSO, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, fderiv_graphDefiningFun_apply m (hux ▸ hh_diff)]
      simp [w₂, hux]
    have heq := h0 ⟨w₁, hw₁_mem⟩ ⟨w₂, hw₂_mem⟩
    rw [hessianBilin_graphDefiningFun_apply m (hux ▸ hh_at)] at heq
    simp only [w₁, w₂, dropCoord_insertCoord, hux, neg_eq_zero] at heq
    exact heq
  · intro h0 w₁ w₂
    rw [hessianBilin_graphDefiningFun_apply m (hux ▸ hh_at), hux, h0]
    simp

/-- Implicit Function Theorem local graph chart around `x₀ ∈ S ∩ U` where `coordPartial F m x₀ ≠ 0`,
shrunk to an open ball `Metric.ball (dropCoord m x₀) r` (`0 < r`). -/
private theorem exists_local_graph_ball {k : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin (k + 1)))} {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x₀ : EuclideanSpace ℝ (Fin (k + 1))}
    (hx₀ : x₀ ∈ S ∩ U) (m : Fin (k + 1)) (hm : coordPartial F m x₀ ≠ 0) :
    ∃ (r : ℝ) (O : Set (EuclideanSpace ℝ (Fin (k + 1)))) (h : EuclideanSpace ℝ (Fin k) → ℝ),
      0 < r ∧ IsOpen O ∧ x₀ ∈ O ∧ O ⊆ U ∧
        ContDiffOn ℝ 2 h (Metric.ball (dropCoord m x₀) r) ∧
        MapsTo (dropCoord m) O (Metric.ball (dropCoord m x₀) r) ∧
        (∀ u ∈ Metric.ball (dropCoord m x₀) r, insertCoord m u (h u) ∈ S ∩ O) ∧
        IsRegularDefiningFunction S O (graphDefiningFun m h) := by
  let Φ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) × ℝ :=
    fun x ↦ (dropCoord m x, F x)
  have hΦ_cd : ContDiffOn ℝ 2 Φ U := (dropCoord m).contDiff.contDiffOn.prodMk hF.contDiffOn
  let dΦ : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
    (dropCoord m).prod (fderiv ℝ F x₀)
  have hdΦ_eq : dΦ = fderiv ℝ Φ x₀ :=
    ((dropCoord m).hasFDerivAt.prodMk (hF.differentiableAt hx₀.2).hasFDerivAt).fderiv.symm
  have hdΦ_inj : Function.Injective dΦ := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero, ← map_sub] at hv
    set w := v₁ - v₂
    have hw_drop : dropCoord m w = 0 := congrArg Prod.fst hv
    have hw_f : fderiv ℝ F x₀ w = 0 := congrArg Prod.snd hv
    have hw_eq : w = (w m) • EuclideanSpace.single m 1 := by
      ext i; rcases eq_or_ne i m with rfl | hne
      · simp [EuclideanSpace.single]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hj := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp) hw_drop) j
        simp only [dropCoord_apply, PiLp.zero_apply] at hj; simp [hj, EuclideanSpace.single, hne]
    rw [hw_eq, map_smul, smul_eq_mul, ← coordPartial_def, mul_eq_zero] at hw_f
    have hw0 : w = 0 := by rw [hw_eq, hw_f.resolve_right hm, zero_smul]
    exact sub_eq_zero.1 hw0
  have hdΦ_surj : Function.Surjective dΦ := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × ℝ) := by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin,
        Module.finrank_self]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hdΦ_inj
  let e : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ :=
    (LinearEquiv.ofBijective dΦ.toLinearMap ⟨hdΦ_inj, hdΦ_surj⟩).toContinuousLinearEquiv
  have he : (e : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin k) × ℝ) =
      fderiv ℝ Φ x₀ :=
    ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun hdΦ_eq v
  obtain ⟨Θ, hΘ, hx₀Θ, hΘU, hΘ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ_cd hF.isOpen hx₀.2 (by norm_num) he
  let V₀ : Set (EuclideanSpace ℝ (Fin k)) := (fun u ↦ (u, (0 : ℝ))) ⁻¹' Θ.target
  have hV₀_open : IsOpen V₀ := Θ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hu₀V₀ : dropCoord m x₀ ∈ V₀ := by
    change (dropCoord m x₀, (0 : ℝ)) ∈ Θ.target
    have hΦx₀ : Θ x₀ = (dropCoord m x₀, 0) := by
      rw [hΘ]; exact Prod.ext rfl (hF.eq_zero_of_mem hx₀)
    rw [← hΦx₀]; exact Θ.map_source hx₀Θ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hV₀_open (dropCoord m x₀) hu₀V₀
  let B := Metric.ball (dropCoord m x₀) r
  let h : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ (Θ.symm (u, 0)) m
  have hh_cd : ContDiffOn ℝ 2 h B :=
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ).contDiff.contDiffOn.comp
      (hΘ_symm.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hu ↦ hr_sub hu)
      (mapsTo_univ _ _)
  have h_graph_mem : ∀ u ∈ B, insertCoord m u (h u) ∈ S ∩ (Θ.source ∩ dropCoord m ⁻¹' B) := by
    intro u huB
    have hu_tgt : (u, (0 : ℝ)) ∈ Θ.target := hr_sub huB
    have hΦ_inv : Φ (Θ.symm (u, 0)) = (u, 0) := by rw [← hΘ]; exact Θ.right_inv hu_tgt
    have hdrop_eq : dropCoord m (Θ.symm (u, 0)) = u := congrArg Prod.fst hΦ_inv
    have hins_eq : insertCoord m u (h u) = Θ.symm (u, 0) := by
      nth_rw 1 [← hdrop_eq]; exact insertCoord_dropCoord_apply m (Θ.symm (u, 0))
    have hsrc : insertCoord m u (h u) ∈ Θ.source := by rw [hins_eq]; exact Θ.map_target hu_tgt
    refine ⟨(hF.mem_iff_eq_zero (hΘU hsrc)).2 (by rw [hins_eq]; exact congrArg Prod.snd hΦ_inv),
      hsrc, ?_⟩
    rw [mem_preimage, dropCoord_insertCoord]; exact huB
  let O := Θ.source ∩ dropCoord m ⁻¹' B
  have hO_open : IsOpen O :=
    Θ.open_source.inter (Metric.isOpen_ball.preimage (dropCoord m).continuous)
  refine ⟨r, O, h, hr_pos, hO_open, ⟨hx₀Θ, Metric.mem_ball_self hr_pos⟩,
    inter_subset_left.trans hΘU, hh_cd, fun _ hx ↦ hx.2, h_graph_mem, ?_⟩
  rw [isRegularDefiningFunction_iff]
  refine ⟨hO_open, contDiffOn_graphDefiningFun m hh_cd fun _ hx ↦ hx.2, ?_, ?_⟩
  · ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨hxS, hxO⟩ ↦ ⟨hxO, ?_⟩, fun ⟨hxO, hgx⟩ ↦ ?_⟩
    · have hΦx : Θ x = (dropCoord m x, 0) := by
        rw [hΘ]; exact Prod.ext rfl ((hF.mem_iff_eq_zero (hΘU hxO.1)).1 hxS)
      have hleft : Θ.symm (dropCoord m x, 0) = x := by rw [← hΦx]; exact Θ.left_inv hxO.1
      rw [graphDefiningFun_def, sub_eq_zero]
      change x m = (Θ.symm (dropCoord m x, 0)) m; rw [hleft]
    · rw [graphDefiningFun_def, sub_eq_zero] at hgx
      have hins : insertCoord m (dropCoord m x) (h (dropCoord m x)) = x := by
        rw [← hgx]; exact insertCoord_dropCoord_apply m x
      refine ⟨?_, hxO⟩; rw [← hins]; exact (h_graph_mem (dropCoord m x) hxO.2).1
  · intro x hx
    exact gradient_graphDefiningFun_ne_zero m
      ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx.2.2)).differentiableAt (by norm_num))

private theorem exists_local_graph_ball_of_isEmbeddedC2Hypersurface {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS : IsEmbeddedC2Hypersurface S)
    {x₀ : EuclideanSpace ℝ (Fin (k + 1))} (hx₀ : x₀ ∈ S) :
    ∃ (m : Fin (k + 1)) (r : ℝ) (O : Set (EuclideanSpace ℝ (Fin (k + 1))))
      (h : EuclideanSpace ℝ (Fin k) → ℝ),
      0 < r ∧ IsOpen O ∧ x₀ ∈ O ∧
        ContDiffOn ℝ 2 h (Metric.ball (dropCoord m x₀) r) ∧
        MapsTo (dropCoord m) O (Metric.ball (dropCoord m x₀) r) ∧
        (∀ u ∈ Metric.ball (dropCoord m x₀) r, insertCoord m u (h u) ∈ S ∩ O) ∧
        IsRegularDefiningFunction S O (graphDefiningFun m h) := by
  obtain ⟨U, F, hx₀U, hF⟩ :=
    (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS x₀ hx₀
  obtain ⟨m, hm⟩ : ∃ m : Fin (k + 1), coordPartial F m x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hF.gradient_ne_zero ⟨hx₀, hx₀U⟩
    ext i; rw [← coordPartial_eq_gradient_apply]; exact hall i
  obtain ⟨r, O, h, hr, hO, hx₀O, _, hh, hO_drop, hmem, hReg⟩ :=
    exists_local_graph_ball hF ⟨hx₀, hx₀U⟩ m hm
  exact ⟨m, r, O, h, hr, hO, hx₀O, hh, hO_drop, hmem, hReg⟩

end GraphCoordinates

/-! ### 4. Vanishing pair coefficients force vanishing second fundamental form -/

section AllCoeffFlat

private theorem secondFundamentalFormVec_eq_zero_of_hessianBilin_pairVec_eq_zero {k : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin (k + 1)))} {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ S ∩ U) {m : Fin (k + 1)} (hm : coordPartial F m x ≠ 0)
    (hij : ∀ i j : Fin (k + 1), hessianBilin F x (pairVec F m i x) (pairVec F m j x) = 0) :
    secondFundamentalFormVec S x = 0 := by
  rw [secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero hF hx]
  intro u v
  have hker : ∀ w : hypersurfaceTangentSpace S x,
      ∑ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i * coordPartial F i x = 0 := by
    intro w
    have hmem : (w : EuclideanSpace ℝ (Fin (k + 1))) ∈
        LinearMap.ker (fderiv ℝ F x).toLinearMap := by
      rw [← hypersurfaceTangentSpace_eq_ker_fderiv hF hx]
      exact w.2
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, fderiv_apply_eq_sum_coordPartial] at hmem
    exact hmem
  have hspan : ∀ w : hypersurfaceTangentSpace S x,
      (∑ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i • pairVec F m i x) =
        (-coordPartial F m x) • (w : EuclideanSpace ℝ (Fin (k + 1))) := by
    intro w
    ext a
    simp only [pairVec_def, EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_sub,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, PiLp.single_apply,
      smul_eq_mul, mul_sub, eq_comm (a := a)]
    rw [Finset.sum_sub_distrib]
    have hs1 : (∑ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i *
        (coordPartial F i x * if m = a then (1 : ℝ) else 0)) = 0 := by
      have : ∀ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i *
          (coordPartial F i x * if m = a then (1 : ℝ) else 0) =
          ((w : EuclideanSpace ℝ (Fin (k + 1))) i * coordPartial F i x) *
            (if m = a then (1 : ℝ) else 0) := fun _ ↦ by ring
      simp_rw [this, ← Finset.sum_mul, hker w, zero_mul]
    have hs2 : (∑ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i *
        (coordPartial F m x * if i = a then (1 : ℝ) else 0)) =
        coordPartial F m x * (w : EuclideanSpace ℝ (Fin (k + 1))) a := by
      have : ∀ i : Fin (k + 1), (w : EuclideanSpace ℝ (Fin (k + 1))) i *
          (coordPartial F m x * if i = a then (1 : ℝ) else 0) =
          if i = a then coordPartial F m x * (w : EuclideanSpace ℝ (Fin (k + 1))) a else 0 := by
        intro i; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hs1, hs2]
    ring
  have hbilin : hessianBilin F x
      ((-coordPartial F m x) • (u : EuclideanSpace ℝ (Fin (k + 1))))
      ((-coordPartial F m x) • (v : EuclideanSpace ℝ (Fin (k + 1)))) = 0 := by
    rw [← hspan u, ← hspan v]
    simp only [map_sum, map_smul, sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hij, mul_zero, Finset.sum_const_zero]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hbilin
  have hneg : -coordPartial F m x ≠ 0 := neg_ne_zero.2 hm
  exact (hbilin.resolve_left hneg).resolve_left hneg

private theorem isClosed_setOf_of_locally_open_compl {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (P : EuclideanSpace ℝ (Fin n) → Prop)
    (hloc : ∀ x₀ : S, ∃ (U O : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen U ∧ x₀.1 ∈ U ∧ IsOpen O ∧ ∀ z ∈ S ∩ U, (¬ P z ↔ z ∈ O)) :
    IsClosed {x : S | P x.1} := by
  rw [← closure_subset_iff_isClosed]
  intro x₀ hx₀
  rw [mem_closure_iff] at hx₀
  obtain ⟨U, O, hU, hx₀U, hO, hiff⟩ := hloc x₀
  by_contra hP
  let W_sub : Set S := Subtype.val ⁻¹' (U ∩ O)
  have hW_open : IsOpen W_sub := (hU.inter hO).preimage continuous_subtype_val
  have hx₀W : x₀ ∈ W_sub := ⟨hx₀U, (hiff x₀.1 ⟨x₀.2, hx₀U⟩).1 hP⟩
  obtain ⟨y, hyW, hyP⟩ := hx₀ W_sub hW_open hx₀W
  exact (hiff y.1 ⟨y.2, hyW.1⟩).2 hyW.2 hyP

private theorem isClosed_secondFundamentalFormVec_eq_zero {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS : IsEmbeddedC2Hypersurface S) :
    IsClosed {x : S | secondFundamentalFormVec S x.1 = 0} := by
  refine isClosed_setOf_of_locally_open_compl
    (fun z ↦ secondFundamentalFormVec S z = 0) fun x₀ ↦ ?_
  obtain ⟨U, F, hx₀U, hF⟩ :=
    (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS x₀.1 x₀.2
  obtain ⟨m, hm⟩ : ∃ m : Fin (k + 1), coordPartial F m x₀.1 ≠ 0 := by
    by_contra hall; push Not at hall
    apply hF.gradient_ne_zero ⟨x₀.2, hx₀U⟩
    ext i; rw [← coordPartial_eq_gradient_apply]; exact hall i
  let U' := U ∩ {x | coordPartial F m x ≠ 0}
  have hU'_open : IsOpen U' :=
    (contDiffOn_coordPartial hF.isOpen hF.contDiffOn m).continuousOn.isOpen_inter_preimage
      hF.isOpen isOpen_compl_singleton
  have hhess_cont : ∀ i j : Fin (k + 1),
      ContinuousOn (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
        hessianBilin F x (pairVec F m i x) (pairVec F m j x)) U' := by
    intro i j
    simp_rw [hessianBilin_def]
    have hH : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ F) x) U' :=
      (((hF.contDiffOn.fderiv_of_isOpen hF.isOpen (m := 1) (by norm_num)).fderiv_of_isOpen
        hF.isOpen (m := 0) le_rfl).continuousOn).mono inter_subset_left
    have hV : ∀ l : Fin (k + 1), ContinuousOn (fun x ↦ pairVec F m l x) U' := by
      intro l
      simp_rw [pairVec_def]
      have hpl : ContinuousOn (coordPartial F l) U' :=
        ((contDiffOn_coordPartial hF.isOpen hF.contDiffOn l).continuousOn).mono inter_subset_left
      have hpm : ContinuousOn (coordPartial F m) U' :=
        ((contDiffOn_coordPartial hF.isOpen hF.contDiffOn m).continuousOn).mono inter_subset_left
      have hcm : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin (k + 1)) ↦
          EuclideanSpace.single m (1 : ℝ)) U' := continuousOn_const
      have hcl : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin (k + 1)) ↦
          EuclideanSpace.single l (1 : ℝ)) U' := continuousOn_const
      exact (hpl.smul hcm).sub (hpm.smul hcl)
    exact (hH.clm_apply (hV i)).clm_apply (hV j)
  let O := ⋃ i : Fin (k + 1), ⋃ j : Fin (k + 1),
    (U' ∩ {z | hessianBilin F z (pairVec F m i z) (pairVec F m j z) ≠ 0})
  have hO_open : IsOpen O := isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦
    (hhess_cont i j).isOpen_inter_preimage hU'_open isOpen_compl_singleton
  refine ⟨U', O, hU'_open, ⟨hx₀U, hm⟩, hO_open, fun z hz ↦ ?_⟩
  have hzSU : z ∈ S ∩ U := ⟨hz.1, hz.2.1⟩
  rw [← ne_eq, not_iff_comm, mem_iUnion]
  simp_rw [mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_exists, not_and, Classical.not_not]
  refine ⟨fun hij ↦ secondFundamentalFormVec_eq_zero_of_hessianBilin_pairVec_eq_zero hF hzSU hz.2.2
      fun i j ↦ hij i j hz.2,
    fun h0 i j _ ↦ ?_⟩
  rw [secondFundamentalFormVec_eq_zero_iff_hessianBilin_eq_zero hF hzSU] at h0
  exact h0 ⟨pairVec F m i z, pairVec_mem_hypersurfaceTangentSpace hF hzSU m i⟩
    ⟨pairVec F m j z, pairVec_mem_hypersurfaceTangentSpace hF hzSU m j⟩

private theorem isClosed_single_mem_hypersurfaceTangentSpace {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS : IsEmbeddedC2Hypersurface S)
    (i : Fin (k + 1)) :
    IsClosed {x : S | EuclideanSpace.single i 1 ∈ hypersurfaceTangentSpace S x.1} := by
  refine isClosed_setOf_of_locally_open_compl
    (fun z ↦ EuclideanSpace.single i 1 ∈ hypersurfaceTangentSpace S z) fun x₀ ↦ ?_
  obtain ⟨U, F, hx₀U, hF⟩ :=
    (isEmbeddedC2Hypersurface_iff_exists_regularDefiningFunction (by omega)).1 hS x₀.1 x₀.2
  refine ⟨U, U ∩ {z | coordPartial F i z ≠ 0}, hF.isOpen, hx₀U,
    (contDiffOn_coordPartial hF.isOpen hF.contDiffOn i).continuousOn.isOpen_inter_preimage
      hF.isOpen isOpen_compl_singleton,
    fun z hz ↦ ?_⟩
  rw [hypersurfaceTangentSpace_eq_ker_fderiv hF hz, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, ← coordPartial_def, ← ne_eq]
  simp [hz.2]

private theorem baireSpace_of_isEmbeddedC2Hypersurface {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsEmbeddedC2Hypersurface S) :
    BaireSpace S := by
  have hloc : LocallyCompactSpace S :=
    (isEmbeddedC2Hypersurface_iff.1 hS).2.isLocallyClosed.locallyCompactSpace
  exact BaireSpace.of_t2Space_locallyCompactSpace

private theorem mem_secondFundamentalFormVec_eq_zero_of_all_coord_not_mem {k : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin (k + 1)))} {F : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hF : IsRegularDefiningFunction S U F) {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ S ∩ U) (hcoeff : ∀ i j : Fin (k + 1), pairCoeff F i j x = 0)
    (hΩ : ∀ i : Fin (k + 1), EuclideanSpace.single i 1 ∉ hypersurfaceTangentSpace S x) :
    secondFundamentalFormVec S x = 0 := by
  have hpartial_ne : ∀ i : Fin (k + 1), coordPartial F i x ≠ 0 := by
    intro i hi
    apply hΩ i
    rw [hypersurfaceTangentSpace_eq_ker_fderiv hF hx, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, ← coordPartial_def]
    exact hi
  let m : Fin (k + 1) := 0
  have hdiag : ∀ i : Fin (k + 1), hessianBilin F x (pairVec F m i x) (pairVec F m i x) = 0 := by
    intro i
    rw [← pairCoeff_eq_hessianBilin_pairVec (hF.contDiffAt hx.2) m i]
    exact hcoeff m i
  refine secondFundamentalFormVec_eq_zero_of_hessianBilin_pairVec_eq_zero hF hx (hpartial_ne m) ?_
  intro i j
  have hrel := pairVec_linear_relation F m i j x
  have hlhs : hessianBilin F x (coordPartial F m x • pairVec F i j x)
      (coordPartial F m x • pairVec F i j x) = 0 := by
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← pairCoeff_eq_hessianBilin_pairVec (hF.contDiffAt hx.2) i j, hcoeff i j, mul_zero]
  rw [hrel] at hlhs
  have hcomm := hessianBilin_comm (hF.contDiffAt hx.2) (pairVec F m j x) (pairVec F m i x)
  simp only [map_sub, map_smul, sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hdiag i, hdiag j, hcomm] at hlhs
  have hprod : -2 * coordPartial F i x * coordPartial F j x *
      hessianBilin F x (pairVec F m i x) (pairVec F m j x) = 0 := by
    linarith
  have hne : -2 * coordPartial F i x * coordPartial F j x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (hpartial_ne i)) (hpartial_ne j)
  exact (mul_eq_zero.1 hprod).resolve_left hne

private theorem hessianBilin_eq_zero_of_coordPartial_eq_zero_on_ball {k : ℕ}
    {h : EuclideanSpace ℝ (Fin ((k + 1) + 1)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin ((k + 1) + 1))} {r : ℝ}
    (hh : ContDiffOn ℝ 2 h (Metric.ball u₀ r)) (a : Fin ((k + 1) + 1))
    (ha : ∀ u ∈ Metric.ball u₀ r, coordPartial h a u = 0)
    (hcoeff : ∀ u ∈ Metric.ball u₀ r,
      (∀ c : Fin ((k + 1) + 1), coordHessian h c c u = 0) ∧
        (∀ c d : Fin ((k + 1) + 1), pairCoeff h c d u = 0))
    (ih : ∀ {S' : Set (EuclideanSpace ℝ (Fin ((k + 1) + 1)))}, IsEmbeddedC2Hypersurface S' →
      (∀ w₀ ∈ S', ∃ U' F', w₀ ∈ U' ∧ IsRegularDefiningFunction S' U' F' ∧
        ∀ w ∈ S' ∩ U', ∀ p q : Fin ((k + 1) + 1), pairCoeff F' p q w = 0) →
      ∀ w ∈ S', secondFundamentalFormVec S' w = 0) :
    ∀ u ∈ Metric.ball u₀ r, hessianBilin h u = 0 := by
  let B := Metric.ball u₀ r
  let v₀ := dropCoord a u₀
  let B_red := Metric.ball v₀ r
  let lift : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin ((k + 1) + 1)) :=
    fun v ↦ insertCoord a v (u₀ a)
  have hlift_mem : ∀ v ∈ B_red, lift v ∈ B := by
    intro v hv
    rw [mem_ball_iff_norm] at hv ⊢
    have hu₀_eq : u₀ = lift v₀ := (insertCoord_dropCoord_apply a u₀).symm
    rw [hu₀_eq, norm_insertCoord_sub_insertCoord_same]
    exact hv
  have hlift_eq_on_B : ∀ u ∈ B, h u = h (lift (dropCoord a u)) := by
    intro u hu
    have h1 : lift (dropCoord a u) ∈ B := hlift_mem (dropCoord a u) <| by
      rw [mem_ball_iff_norm] at hu ⊢
      have hsub : dropCoord a u - v₀ = dropCoord a (u - u₀) := by rw [map_sub]
      rw [hsub]
      exact (norm_dropCoord_le a (u - u₀)).trans_lt hu
    have hdiff_eq : u - lift (dropCoord a u) = (u a - u₀ a) • EuclideanSpace.single a 1 := by
      ext j; rcases eq_or_ne j a with rfl | hne
      · simp [lift, EuclideanSpace.single]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne; simp [lift, EuclideanSpace.single, hne]
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        lift (dropCoord a u) + t • (u - lift (dropCoord a u)) ∈ B := by
      intro t ht
      have hconv : (1 - t) • lift (dropCoord a u) + t • u ∈ B :=
        (convex_ball u₀ r) h1 hu (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      convert hconv using 1; module
    have heq := TauCeti.apply_add_eq_of_fderiv_apply_eq_zero (𝕂 := ℝ)
      (z := lift (dropCoord a u)) (v := u - lift (dropCoord a u))
      (fun t ht ↦ (hh.contDiffAt (Metric.isOpen_ball.mem_nhds (hseg t ht))).differentiableAt
        (by norm_num))
      (fun t ht ↦ by
        have ha_t := ha _ (hseg t ht)
        rw [hdiff_eq] at ha_t ⊢
        rw [map_smul, smul_eq_mul, ← coordPartial_def, ← mul_zero (u.ofLp a - u₀.ofLp a)]
        exact congrArg _ ha_t)
    rwa [add_sub_cancel] at heq
  let h_red : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := h ∘ lift
  have hh_red_cd : ContDiffOn ℝ 2 h_red B_red := by
    have hlift_cd : ContDiff ℝ 2 lift :=
      (contDiff_insertCoord a).of_le le_top |>.comp (contDiff_id.prodMk contDiff_const)
    exact hh.comp hlift_cd.contDiffOn hlift_mem
  have h_eq_comp : ∀ u ∈ B, h u = h_red (dropCoord a u) := fun u hu ↦ hlift_eq_on_B u hu
  let m' : Fin ((k + 1) + 1) := 0
  let O' : Set (EuclideanSpace ℝ (Fin ((k + 1) + 1))) := dropCoord m' ⁻¹' B_red
  let M : Set (EuclideanSpace ℝ (Fin ((k + 1) + 1))) :=
    {w ∈ O' | graphDefiningFun m' h_red w = 0}
  have hO'_open : IsOpen O' := Metric.isOpen_ball.preimage (dropCoord m').continuous
  have hReg_M : IsRegularDefiningFunction M O' (graphDefiningFun m' h_red) := by
    rw [isRegularDefiningFunction_iff]
    refine ⟨hO'_open, contDiffOn_graphDefiningFun m' hh_red_cd fun _ hw ↦ hw, ?_, ?_⟩
    · ext w; simp [M]
    · intro w hw
      exact gradient_graphDefiningFun_ne_zero m'
        ((hh_red_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hw.2)).differentiableAt (by norm_num))
  have hM_emb : IsEmbeddedC2Hypersurface M :=
    isEmbeddedC2Hypersurface_of_global_regularDefiningFunction (by omega)
      (fun _ hw ↦ hw.1) hReg_M
  have hM_coeff : ∀ w ∈ M, ∀ p q : Fin ((k + 1) + 1),
      pairCoeff (graphDefiningFun m' h_red) p q w = 0 := by
    intro w hw p q
    have hvB : dropCoord m' w ∈ B_red := hw.1
    have hv_cd : ContDiffAt ℝ 2 h_red (dropCoord m' w) :=
      hh_red_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hvB)
    have huB : lift (dropCoord m' w) ∈ B := hlift_mem _ hvB
    have hgerm : h =ᶠ[𝓝 (lift (dropCoord m' w))] h_red ∘ dropCoord a :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds huB) fun z hz ↦ h_eq_comp z hz
    have hda : dropCoord a (lift (dropCoord m' w)) = dropCoord m' w := by simp [lift]
    have hv_cd' : ContDiffAt ℝ 2 h_red (dropCoord a (lift (dropCoord m' w))) := by rwa [hda]
    have hcomp_part : ∀ c : Fin (k + 1),
        coordPartial h_red c (dropCoord m' w) =
          coordPartial h (a.succAbove c) (lift (dropCoord m' w)) := by
      intro c
      rw [coordPartial_congr_nhds hgerm, coordPartial_def, coordPartial_def]
      have hd := ((hv_cd'.differentiableAt (by norm_num)).hasFDerivAt.comp
        (lift (dropCoord m' w)) (dropCoord a).hasFDerivAt).fderiv
      rw [hd, ContinuousLinearMap.comp_apply, dropCoord_single_succAbove, hda]
    have hcomp_hess : ∀ c d : Fin (k + 1),
        coordHessian h_red c d (dropCoord m' w) =
          coordHessian h (a.succAbove c) (a.succAbove d) (lift (dropCoord m' w)) := by
      intro c d
      rw [coordHessian_congr_nhds hgerm, coordHessian_def, coordHessian_def,
        hessianBilin_comp_clm (dropCoord a) hv_cd', dropCoord_single_succAbove,
        dropCoord_single_succAbove, hda]
    obtain ⟨hrem1, hrem2⟩ := rem_graph_pairCoeff m' hv_cd
    obtain ⟨hc1, hc2⟩ := hcoeff (lift (dropCoord m' w)) huB
    rcases eq_or_ne p m' with rfl | hp
    · rcases eq_or_ne q m' with rfl | hq
      · exact pairCoeff_self _ m' w
      · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [hrem1 c, hcomp_hess c c, hc1 (a.succAbove c), neg_zero]
    · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hp
      rcases eq_or_ne q m' with rfl | hq
      · rw [pairCoeff_symm (hReg_M.contDiffAt hw.1), hrem1 c, hcomp_hess c c,
          hc1 (a.succAbove c), neg_zero]
      · obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq hq
        rw [hrem2 c d, pairCoeff_def, hcomp_part c, hcomp_part d, hcomp_hess c c, hcomp_hess d d,
          hcomp_hess c d, ← pairCoeff_def, hc2 (a.succAbove c) (a.succAbove d), neg_zero]
  have hM_II : ∀ w ∈ M, secondFundamentalFormVec M w = 0 :=
    ih hM_emb fun w₀ hw₀ ↦ ⟨O', graphDefiningFun m' h_red, hw₀.1, hReg_M,
      fun w hw ↦ hM_coeff w hw.1⟩
  have hred_hess : ∀ v ∈ B_red, hessianBilin h_red v = 0 := by
    intro v hvB
    let w := insertCoord m' v (h_red v)
    have hwO' : w ∈ O' := by simp [O', w, hvB]
    have hwM : w ∈ M := ⟨hwO', by simp [w, graphDefiningFun_def]⟩
    exact (secondFundamentalFormVec_eq_zero_iff_hessianBilin_graph_eq_zero m' Metric.isOpen_ball
      hh_red_cd hReg_M hvB hwO').1 (hM_II w hwM)
  intro u huB
  have hgerm : h =ᶠ[𝓝 u] h_red ∘ dropCoord a :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds huB) fun z hz ↦ h_eq_comp z hz
  have hvB : dropCoord a u ∈ B_red := by
    rw [mem_ball_iff_norm] at huB ⊢
    have hsub : dropCoord a u - v₀ = dropCoord a (u - u₀) := by rw [map_sub]
    rw [hsub]
    exact (norm_dropCoord_le a (u - u₀)).trans_lt huB
  ext y₁ y₂
  rw [hessianBilin_congr_nhds hgerm,
    hessianBilin_comp_clm (dropCoord a) (hh_red_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hvB)),
    hred_hess (dropCoord a u) hvB]
  simp

/-- **Coefficient vanishing forces flatness**: if `2 ≤ n`, `S ⊆ ℝ^n`
is an embedded `C^2` hypersurface, and near each point of `S` all pair coefficients
`pairCoeff F i j` vanish for some local regular defining function `F`, then
`secondFundamentalFormVec S x = 0` for every `x ∈ S`. -/
theorem lem_allcoeffflat {n : ℕ} (hn : 2 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsEmbeddedC2Hypersurface S)
    (hcoeff : ∀ x₀ ∈ S, ∃ U F, x₀ ∈ U ∧ IsRegularDefiningFunction S U F ∧
      ∀ x ∈ S ∩ U, ∀ i j : Fin n, pairCoeff F i j x = 0) :
    ∀ x ∈ S, secondFundamentalFormVec S x = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro x₀ hx₀
    obtain ⟨U, F, hx₀U, hF, hzero⟩ := hcoeff x₀ hx₀
    let S' := S ∩ U
    have hS' : IsEmbeddedC2Hypersurface S' := hS.inter_isOpen hF.isOpen
    have hF' : IsRegularDefiningFunction S' U F := by
      rw [isRegularDefiningFunction_iff]
      refine ⟨hF.isOpen, hF.contDiffOn, ?_, ?_⟩
      · rw [inter_assoc, inter_self]; exact hF.inter_eq
      · intro x hx; rw [inter_assoc, inter_self] at hx; exact hF.gradient_ne_zero hx
    have hM0 : levelSetMinOp F x₀ = 0 := by
      rw [levelSetMinOp_eq_sum_pairCoeff (hF.contDiffAt hx₀U)]
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hzero x₀ ⟨hx₀, hx₀U⟩ i j
    have hH0 : meanCurvatureVec S' x₀ = 0 :=
      (meanCurvatureVec_eq_zero_iff_levelSetMinOp_eq_zero (by omega) hF'
        ⟨⟨hx₀, hx₀U⟩, hx₀U⟩).2 hM0
    let b := stdOrthonormalBasis ℝ (hypersurfaceTangentSpace S' x₀)
    have hfin : Module.finrank ℝ (hypersurfaceTangentSpace S' x₀) = 1 := by
      rw [finrank_hypersurfaceTangentSpace hS' ⟨hx₀, hx₀U⟩]
    let α₀ : Fin (Module.finrank ℝ (hypersurfaceTangentSpace S' x₀)) := ⟨0, by omega⟩
    have huniq : Unique (Fin (Module.finrank ℝ (hypersurfaceTangentSpace S' x₀))) :=
      ⟨⟨α₀⟩, fun α ↦ Fin.ext (by omega)⟩
    have hsum_b := smul_meanCurvatureVec_eq_sum (by omega) S' x₀ b
    rw [hH0, smul_zero, Fintype.sum_unique] at hsum_b
    have hb0 : secondFundamentalFormVec S' x₀ (b default) (b default) = 0 := hsum_b.symm
    have hII_S' : secondFundamentalFormVec S' x₀ = 0 := by
      refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      have hu : u = (b.repr u default) • b default := by
        have := (b.sum_repr u).symm; rwa [Fintype.sum_unique] at this
      have hv : v = (b.repr v default) • b default := by
        have := (b.sum_repr v).symm; rwa [Fintype.sum_unique] at this
      rw [hu, hv]
      simp [hb0]
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    let u' : hypersurfaceTangentSpace S' x₀ := ⟨(u : EuclideanSpace ℝ (Fin 2)), by
      rw [hypersurfaceTangentSpace_inter_isOpen S hF.isOpen hx₀U]; exact u.2⟩
    let v' : hypersurfaceTangentSpace S' x₀ := ⟨(v : EuclideanSpace ℝ (Fin 2)), by
      rw [hypersurfaceTangentSpace_inter_isOpen S hF.isOpen hx₀U]; exact v.2⟩
    have h1 := secondFundamentalFormVec_inter_isOpen hS hF.isOpen hx₀ hx₀U
      (u₁ := u') (v₁ := u) rfl (u₂ := v') (v₂ := v) rfl
    rw [← h1, hII_S']; rfl
  | succ m hm_le ih =>
    rcases m with _ | _ | k
    · omega
    · omega
    · have : BaireSpace S := baireSpace_of_isEmbeddedC2Hypersurface hS
      let A : Set S := {x : S | secondFundamentalFormVec S x.1 = 0}
      have hA_closed : IsClosed A := isClosed_secondFundamentalFormVec_eq_zero hS
      let Ω : Set S :=
        {x : S | ∀ i : Fin ((k + 1) + 1 + 1),
          EuclideanSpace.single i 1 ∉ hypersurfaceTangentSpace S x.1}
      have hΩ_sub : Ω ⊆ A := by
        intro x hxΩ
        obtain ⟨U, F, hxU, hF, hzero⟩ := hcoeff x.1 x.2
        exact mem_secondFundamentalFormVec_eq_zero_of_all_coord_not_mem hF ⟨x.2, hxU⟩
          (hzero x.1 ⟨x.2, hxU⟩) hxΩ
      let W : Set S := (closure Ω)ᶜ
      have hW_open : IsOpen W := isClosed_closure.isOpen_compl
      have : BaireSpace W := hW_open.baireSpace
      let Z : Fin ((k + 1) + 1 + 1) → Set W :=
        fun i ↦ {y : W | EuclideanSpace.single i 1 ∈ hypersurfaceTangentSpace S y.1.1}
      have hZ_closed : ∀ i : Fin ((k + 1) + 1 + 1), IsClosed (Z i) := fun i ↦
        (isClosed_single_mem_hypersurfaceTangentSpace hS i).preimage continuous_subtype_val
      have hZ_cover : (⋃ i : Fin ((k + 1) + 1 + 1), Z i) = Set.univ := by
        ext y; simp only [mem_iUnion, mem_univ, iff_true, Z, mem_ofPred_eq]
        by_contra hall; push Not at hall; exact y.2 (subset_closure hall)
      have hdense : Dense (⋃ i : Fin ((k + 1) + 1 + 1), interior (Z i)) :=
        dense_iUnion_interior_of_closed hZ_closed hZ_cover
      have hW_sub : W ⊆ A := by
        have hsub_int : (⋃ i : Fin ((k + 1) + 1 + 1), interior (Z i)) ⊆ {y : W | y.1 ∈ A} := by
          rintro y hy
          rcases mem_iUnion.1 hy with ⟨i, hyi⟩
          have hopen_int : IsOpen ((Subtype.val : W → S) '' interior (Z i)) :=
            hW_open.isOpenMap_subtype_val _ isOpen_interior
          rw [isOpen_induced_iff] at hopen_int
          rcases hopen_int with ⟨V_amb, hV_open, hV_eq⟩
          have hy_mem : y.1 ∈ (Subtype.val : W → S) '' interior (Z i) := ⟨y, hyi, rfl⟩
          have hy_V : y.1.1 ∈ V_amb := (Set.ext_iff.1 hV_eq y.1).2 hy_mem
          have hV_tan : ∀ z ∈ S ∩ V_amb,
              EuclideanSpace.single i 1 ∈ hypersurfaceTangentSpace S z := by
            intro z hz
            have hz_sub : (⟨z, hz.1⟩ : S) ∈ (Subtype.val : W → S) '' interior (Z i) := by
              rw [← hV_eq]; exact hz.2
            rcases hz_sub with ⟨y', hy'i, hy'_eq⟩
            have hy'_mem : y' ∈ Z i := interior_subset hy'i
            have hzeq : z = y'.1.1 := congrArg Subtype.val hy'_eq.symm
            rw [hzeq]; exact hy'_mem
          obtain ⟨U₀, F₀, hyU₀, hF₀, hzero₀⟩ := hcoeff y.1.1 y.1.2
          let U := U₀ ∩ V_amb
          have hF : IsRegularDefiningFunction S U F₀ :=
            hF₀.mono_isOpen (hF₀.isOpen.inter hV_open) inter_subset_left
          have hyU : y.1.1 ∈ U := ⟨hyU₀, hy_V⟩
          obtain ⟨m, hm⟩ : ∃ m : Fin ((k + 1) + 1 + 1), coordPartial F₀ m y.1.1 ≠ 0 := by
            by_contra hall; push Not at hall
            apply hF.gradient_ne_zero ⟨y.1.2, hyU⟩
            ext l; rw [← coordPartial_eq_gradient_apply]; exact hall l
          have hmi : m ≠ i := by
            rintro rfl
            have htan := hV_tan y.1.1 ⟨y.1.2, hy_V⟩
            rw [hypersurfaceTangentSpace_eq_ker_fderiv hF ⟨y.1.2, hyU⟩, LinearMap.mem_ker,
              ContinuousLinearMap.coe_coe, ← coordPartial_def] at htan
            exact hm htan
          obtain ⟨a, ha_eq⟩ := Fin.exists_succAbove_eq hmi.symm
          obtain ⟨r, O, h, hr, _, hyO, hOU, hh_cd, _, h_graph_mem, hReg_graph⟩ :=
            exists_local_graph_ball hF ⟨y.1.2, hyU⟩ m hm
          have ha_zero : ∀ u ∈ Metric.ball (dropCoord m y.1.1) r, coordPartial h a u = 0 := by
            intro u huB
            have hxSO := h_graph_mem u huB
            have htan := hV_tan _ ⟨hxSO.1, (hOU hxSO.2).2⟩
            have hux : dropCoord m (insertCoord m u (h u)) = u := dropCoord_insertCoord m u (h u)
            have hdiff_u : DifferentiableAt ℝ h (dropCoord m (insertCoord m u (h u))) := by
              rw [hux]
              exact (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds huB)).differentiableAt
                (by norm_num)
            rw [hypersurfaceTangentSpace_eq_ker_fderiv hReg_graph hxSO, LinearMap.mem_ker,
              ContinuousLinearMap.coe_coe, ← coordPartial_def, ← ha_eq,
              coordPartial_graphDefiningFun_succAbove m hdiff_u a, hux, neg_eq_zero] at htan
            exact htan
          have hgraph_coeff : ∀ u ∈ Metric.ball (dropCoord m y.1.1) r,
              (∀ c : Fin ((k + 1) + 1), coordHessian h c c u = 0) ∧
                (∀ c d : Fin ((k + 1) + 1), pairCoeff h c d u = 0) := by
            intro u huB
            have hxSO := h_graph_mem u huB
            have hxU : insertCoord m u (h u) ∈ S ∩ U := ⟨hxSO.1, hOU hxSO.2⟩
            have hh_at : ContDiffAt ℝ 2 h (dropCoord m (insertCoord m u (h u))) := by
              rw [dropCoord_insertCoord]
              exact hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds huB)
            obtain ⟨hrem1, hrem2⟩ := rem_graph_pairCoeff m hh_at
            have hp_zero : ∀ p q : Fin ((k + 1) + 1 + 1),
                pairCoeff (graphDefiningFun m h) p q (insertCoord m u (h u)) = 0 := by
              intro p q
              rw [pairCoeff_eq_zero_iff_of_isRegularDefiningFunction hReg_graph hF
                ⟨hxSO.1, ⟨hxSO.2, hxU.2⟩⟩ p q]
              exact hzero₀ _ ⟨hxU.1, hxU.2.1⟩ p q
            refine ⟨fun c ↦ ?_, fun c d ↦ ?_⟩
            · have h1 := hrem1 c; rw [dropCoord_insertCoord, hp_zero] at h1; linarith
            · have h2 := hrem2 c d; rw [dropCoord_insertCoord, hp_zero] at h2; linarith
          have hhess_zero := hessianBilin_eq_zero_of_coordPartial_eq_zero_on_ball hh_cd a
            ha_zero hgraph_coeff ih
          have hy_ins : insertCoord m (dropCoord m y.1.1) (h (dropCoord m y.1.1)) = y.1.1 := by
            have hgy : graphDefiningFun m h y.1.1 = 0 :=
              hReg_graph.eq_zero_of_mem ⟨y.1.2, hyO⟩
            rw [graphDefiningFun_def, sub_eq_zero] at hgy
            rw [← hgy]; exact insertCoord_dropCoord_apply m y.1.1
          change secondFundamentalFormVec S y.1.1 = 0
          rw [← hy_ins]
          exact (secondFundamentalFormVec_eq_zero_iff_hessianBilin_graph_eq_zero m
            Metric.isOpen_ball hh_cd hReg_graph (Metric.mem_ball_self hr)
            (hy_ins.symm ▸ hyO)).2 (hhess_zero _ (Metric.mem_ball_self hr))
        have hclosed_W : IsClosed {y : W | y.1 ∈ A} := hA_closed.preimage continuous_subtype_val
        have hcl := hclosed_W.closure_subset_iff.2 hsub_int
        rw [hdense.closure_eq] at hcl
        exact fun x hxW ↦ hcl (mem_univ ⟨x, hxW⟩)
      have hdense_ΩW : Dense (Ω ∪ W) := by
        rw [dense_iff_closure_eq]
        refine eq_univ_of_univ_subset fun x _ ↦ ?_
        by_cases hx : x ∈ closure Ω
        · exact closure_mono subset_union_left hx
        · exact subset_closure (Or.inr hx)
      have hcl_A : closure (Ω ∪ W) ⊆ A :=
        hA_closed.closure_subset_iff.2 (union_subset hΩ_sub hW_sub)
      rw [hdense_ΩW.closure_eq] at hcl_A
      exact fun x hxS ↦ hcl_A (mem_univ ⟨x, hxS⟩)

end AllCoeffFlat

/-! ### 5. Flatness-to-affine-hyperplane characterization -/

section AffineHyperplaneCharacterization

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin n)` is a **connected open subset of an affine hyperplane**
if `S` is connected and there exist `a ≠ 0`, `b : ℝ`, and an open set `U` such that
`S = {x | ⟪a, x⟫ = b} ∩ U`. -/
def IsConnectedOpenInAffineHyperplane {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsConnected S ∧
    ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))),
      a ≠ 0 ∧ IsOpen U ∧ S = {x | ⟪a, x⟫ = b} ∩ U

theorem isConnectedOpenInAffineHyperplane_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsConnectedOpenInAffineHyperplane S ↔
      IsConnected S ∧
        ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))),
          a ≠ 0 ∧ IsOpen U ∧ S = {x | ⟪a, x⟫ = b} ∩ U := by rfl

@[simp, grind =]
theorem isConnectedOpenInAffineHyperplane_iff {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsConnectedOpenInAffineHyperplane S ↔
      IsConnected S ∧
        ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (U : Set (EuclideanSpace ℝ (Fin n))),
          a ≠ 0 ∧ IsOpen U ∧ S = {x | ⟪a, x⟫ = b} ∩ U := by rfl

/-- Equivalence between `IsConnectedOpenInAffineHyperplane S` and `S` being a connected subset
contained in `{x | ⟪a, x⟫ = b}` (`a ≠ 0`) that is relatively open in `{x | ⟪a, x⟫ = b}`. -/
theorem isConnectedOpenInAffineHyperplane_iff_isOpen_subtype {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} :
    IsConnectedOpenInAffineHyperplane S ↔
      IsConnected S ∧
        ∃ (a : EuclideanSpace ℝ (Fin n)) (b : ℝ),
          a ≠ 0 ∧ S ⊆ {x | ⟪a, x⟫ = b} ∧
            IsOpen ((Subtype.val : {x | ⟪a, x⟫ = b} → EuclideanSpace ℝ (Fin n)) ⁻¹' S) := by
  rw [isConnectedOpenInAffineHyperplane_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨a, b, U, ha, hU, rfl⟩
    refine ⟨a, b, ha, inter_subset_left, ?_⟩
    rw [isOpen_induced_iff]
    refine ⟨U, hU, ?_⟩
    ext ⟨x, hx⟩
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · rintro ⟨a, b, ha, hSP, hopen⟩
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨U, hU, hUeq⟩
    refine ⟨a, b, U, ha, hU, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hxS ↦ ⟨hSP hxS, ?_⟩, fun ⟨hxP, hxU⟩ ↦ ?_⟩
    · have hmem : (⟨x, hSP hxS⟩ : {z | ⟪a, z⟫ = b}) ∈ Subtype.val ⁻¹' S := hxS
      rwa [← hUeq] at hmem
    · have hmem : (⟨x, hxP⟩ : {z | ⟪a, z⟫ = b}) ∈ Subtype.val ⁻¹' U := hxU
      rwa [hUeq] at hmem

private theorem eq_of_mem_hyperplane_of_dropCoord_eq {k : ℕ}
    {a x y : EuclideanSpace ℝ (Fin (k + 1))} {b : ℝ} {m : Fin (k + 1)} (ham : a m ≠ 0)
    (hx : ⟪a, x⟫ = b) (hy : ⟪a, y⟫ = b) (hdrop : dropCoord m x = dropCoord m y) :
    x = y := by
  have hinner_diff : ⟪x - y, a⟫ = 0 := by
    rw [real_inner_comm, inner_sub_right, hx, hy, sub_self]
  have hsplit := Fin.sum_univ_succAbove (fun i ↦ a.ofLp i * (x - y).ofLp i) m
  dsimp only at hsplit
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hsplit] at hinner_diff
  have hrest : (∑ j : Fin k, a.ofLp (m.succAbove j) * (x - y).ofLp (m.succAbove j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp) hdrop) j
    simp only [dropCoord_apply] at hj; simp [hj]
  rw [hrest, add_zero, PiLp.sub_apply, mul_eq_zero] at hinner_diff
  have hxm : x m = y m := sub_eq_zero.1 (hinner_diff.resolve_left ham)
  ext i; rcases eq_or_ne i m with rfl | hne
  · exact hxm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have hj := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp) hdrop) j
    simpa [dropCoord_apply] using hj

private theorem exists_global_normal_of_secondFundamentalFormVec_eq_zero {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S)
    (hII : ∀ x ∈ S, secondFundamentalFormVec S x = 0) :
    ∃ a : EuclideanSpace ℝ (Fin (k + 1)), a ≠ 0 ∧
      ∀ x ∈ S, (hypersurfaceTangentSpace S x)ᗮ = ℝ ∙ a := by
  have : PreconnectedSpace S := (isConnected_iff_connectedSpace.1 hS_conn).toPreconnectedSpace
  obtain ⟨x₀, hx₀S⟩ := hS_conn.nonempty
  have hnorm_loc : IsLocallyConstant (fun x : S ↦ (hypersurfaceTangentSpace S x.1)ᗮ) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x₁
    obtain ⟨m, r, O, h, hr, hO_open, hx₁O, hh_cd, hO_drop, h_graph_mem, hReg_graph⟩ :=
      exists_local_graph_ball_of_isEmbeddedC2Hypersurface hS x₁.2
    let B := Metric.ball (dropCoord m x₁.1) r
    have hhess_h : ∀ u ∈ B, hessianBilin h u = 0 := fun u huB ↦
      (secondFundamentalFormVec_eq_zero_iff_hessianBilin_graph_eq_zero m Metric.isOpen_ball
        hh_cd hReg_graph huB (h_graph_mem u huB).2).1 (hII _ (h_graph_mem u huB).1)
    have hfderiv_h_const : ∀ u ∈ B, fderiv ℝ h u = fderiv ℝ h (dropCoord m x₁.1) := fun u huB ↦
      apply_add_eq_on_ball hr huB
        (fun z hz ↦ ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
          (m := 1) le_rfl).differentiableAt (by norm_num))
        (fun z hz ↦ by have hd := hhess_h z hz; rw [hessianBilin_def] at hd; rw [hd]; rfl)
    have hO_nhds : {x : S | x.1 ∈ O} ∈ 𝓝 x₁ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hO_open.mem_nhds hx₁O)
    filter_upwards [hO_nhds] with x hxO
    have hgrad_eq : gradient (graphDefiningFun m h) x.1 = gradient (graphDefiningFun m h) x₁.1 := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, inner_gradient_left,
        fderiv_graphDefiningFun_apply m
          ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hO_drop hxO))).differentiableAt
            (by norm_num)),
        fderiv_graphDefiningFun_apply m
          ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (hO_drop hx₁O))).differentiableAt
            (by norm_num)),
        hfderiv_h_const _ (hO_drop hxO), hfderiv_h_const _ (hO_drop hx₁O)]
    rw [orthogonal_hypersurfaceTangentSpace_eq_span_gradient hReg_graph ⟨x.2, hxO⟩,
      orthogonal_hypersurfaceTangentSpace_eq_span_gradient hReg_graph ⟨x₁.2, hx₁O⟩, hgrad_eq]
  obtain ⟨a_sub, ha_sub_ne, ha_span⟩ :=
    finrank_eq_one_iff'.1 (finrank_orthogonal_hypersurfaceTangentSpace hS hx₀S)
  refine ⟨a_sub.1, Subtype.coe_ne_coe.2 ha_sub_ne, fun x hxS ↦ ?_⟩
  rw [congrFun (hnorm_loc.eq_const ⟨x₀, hx₀S⟩) ⟨x, hxS⟩]
  ext v; rw [Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := ha_span ⟨v, hv⟩; exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩; exact Submodule.smul_mem _ c a_sub.2

private theorem subset_hyperplane_of_orthogonal_eq_span {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S) {a : EuclideanSpace ℝ (Fin (k + 1))}
    (horth : ∀ x ∈ S, (hypersurfaceTangentSpace S x)ᗮ = ℝ ∙ a) :
    ∃ b : ℝ, S ⊆ {x | ⟪a, x⟫ = b} := by
  have : PreconnectedSpace S := (isConnected_iff_connectedSpace.1 hS_conn).toPreconnectedSpace
  obtain ⟨x₀, hx₀S⟩ := hS_conn.nonempty
  have htan_eq : ∀ x ∈ S, hypersurfaceTangentSpace S x = (ℝ ∙ a)ᗮ := fun x hxS ↦ by
    rw [← Submodule.orthogonal_orthogonal (hypersurfaceTangentSpace S x), horth x hxS]
  have hinner_loc : IsLocallyConstant (fun x : S ↦ ⟪a, x.1⟫) := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x₁
    obtain ⟨m, r, O, h, hr, hO_open, hx₁O, hh_cd, hO_drop, h_graph_mem, hReg_graph⟩ :=
      exists_local_graph_ball_of_isEmbeddedC2Hypersurface hS x₁.2
    let B := Metric.ball (dropCoord m x₁.1) r
    let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
      fun u ↦ insertCoord m u (h u)
    have hφ_cd : ContDiffOn ℝ 2 φ B :=
      (contDiff_insertCoord m).of_le le_top |>.comp_contDiffOn (contDiffOn_id.prodMk hh_cd)
    have hinner_u : ∀ u ∈ B, (fun w ↦ ⟪a, φ w⟫) u = (fun w ↦ ⟪a, φ w⟫) (dropCoord m x₁.1) := by
      intro u huB
      refine apply_add_eq_on_ball (g := fun w ↦ ⟪a, φ w⟫) hr huB
        (fun w hwB ↦ (innerSL ℝ a).differentiableAt.comp w
          ((hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hwB)).differentiableAt (by norm_num)))
        (fun w hwB ↦ ?_)
      have hφw_diff : DifferentiableAt ℝ φ w :=
        (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hwB)).differentiableAt (by norm_num)
      have hd : fderiv ℝ (fun z ↦ ⟪a, φ z⟫) w = (innerSL ℝ a).comp (fderiv ℝ φ w) := by
        have hc := fderiv_comp w (innerSL ℝ a).differentiableAt hφw_diff
        rwa [(innerSL ℝ a).fderiv] at hc
      rw [hd, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      have hcomp0 : graphDefiningFun m h ∘ φ =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hwB) fun q _ ↦ by
          simp [φ, graphDefiningFun_def]
      have hfd0 : fderiv ℝ (graphDefiningFun m h ∘ φ) w = 0 := by rw [hcomp0.fderiv_eq]; simp
      have hcomp_fd := fderiv_comp w (hReg_graph.differentiableAt (h_graph_mem w hwB).2) hφw_diff
      rw [hcomp_fd] at hfd0
      have happly := DFunLike.congr_fun hfd0 (u - dropCoord m x₁.1)
      rw [ContinuousLinearMap.comp_apply, zero_apply, ← inner_gradient_left] at happly
      have hgrad_mem : gradient (graphDefiningFun m h) (φ w) ∈ ℝ ∙ a := by
        rw [← horth (φ w) (h_graph_mem w hwB).1,
          orthogonal_hypersurfaceTangentSpace_eq_span_gradient hReg_graph (h_graph_mem w hwB)]
        exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hgrad_mem
      have hc_ne : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc
        exact hReg_graph.gradient_ne_zero (h_graph_mem w hwB) hc.symm
      rw [← hc, real_inner_smul_left, mul_eq_zero] at happly
      exact happly.resolve_left hc_ne
    have hO_nhds : {x : S | x.1 ∈ O} ∈ 𝓝 x₁ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hO_open.mem_nhds hx₁O)
    filter_upwards [hO_nhds] with x hxO
    have hx_ins : φ (dropCoord m x.1) = x.1 := by
      have hgx : graphDefiningFun m h x.1 = 0 := hReg_graph.eq_zero_of_mem ⟨x.2, hxO⟩
      rw [graphDefiningFun_def, sub_eq_zero] at hgx
      simp only [φ, ← hgx, insertCoord_dropCoord_apply]
    have hx₁_ins : φ (dropCoord m x₁.1) = x₁.1 := by
      have hgx₁ : graphDefiningFun m h x₁.1 = 0 := hReg_graph.eq_zero_of_mem ⟨x₁.2, hx₁O⟩
      rw [graphDefiningFun_def, sub_eq_zero] at hgx₁
      simp only [φ, ← hgx₁, insertCoord_dropCoord_apply]
    have hiu := hinner_u _ (hO_drop hxO)
    dsimp only at hiu
    rw [← hx_ins, hiu, hx₁_ins]
  exact ⟨⟪a, x₀⟫, fun x hxS ↦ congrFun (hinner_loc.eq_const ⟨x₀, hx₀S⟩) ⟨x, hxS⟩⟩

/-- **Flatness-to-affine-hyperplane characterization**: a connected embedded `C^2` hypersurface
`S ⊆ ℝ^n` (`2 ≤ n`) with identically vanishing second fundamental form is a connected open subset
of an affine hyperplane. -/
theorem isConnectedOpenInAffineHyperplane_of_secondFundamentalFormVec_eq_zero {n : ℕ}
    (hn : 2 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conn : IsConnected S)
    (hS : IsEmbeddedC2Hypersurface S)
    (hII : ∀ x ∈ S, secondFundamentalFormVec S x = 0) :
    IsConnectedOpenInAffineHyperplane S := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  obtain ⟨a, ha_ne, horth⟩ :=
    exists_global_normal_of_secondFundamentalFormVec_eq_zero hS_conn hS hII
  obtain ⟨b, hS_sub_P⟩ := subset_hyperplane_of_orthogonal_eq_span hS_conn hS horth
  have htan_eq : ∀ x ∈ S, hypersurfaceTangentSpace S x = (ℝ ∙ a)ᗮ := fun x hxS ↦ by
    rw [← Submodule.orthogonal_orthogonal (hypersurfaceTangentSpace S x), horth x hxS]
  rw [isConnectedOpenInAffineHyperplane_iff_isOpen_subtype]
  refine ⟨hS_conn, a, b, ha_ne, hS_sub_P, ?_⟩
  obtain ⟨m, ham⟩ : ∃ m : Fin (k + 1), a m ≠ 0 := by
    by_contra hall; push Not at hall; apply ha_ne; ext i; exact hall i
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x₁, hx₁P⟩ hx₁S
  change x₁ ∈ S at hx₁S
  obtain ⟨φ, u₁, hparam⟩ := hS.exists_isLocalC2ParamAt hx₁S
  obtain ⟨_, W, O, _, hW, hu₁W, _, _, hφW, _, hφu₁, hinjφ, hSO, _⟩ := isLocalC2ParamAt_iff.1 hparam
  let ψ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := (dropCoord m) ∘ φ
  have hψ_cd : ContDiffOn ℝ 2 ψ W := (dropCoord m).contDiff.contDiffOn.comp hφW (mapsTo_univ _ _)
  have hφ_diff : DifferentiableAt ℝ φ u₁ :=
    (hφW.contDiffAt (hW.mem_nhds hu₁W)).differentiableAt (by norm_num)
  have hdψ_inj : Function.Injective (fderiv ℝ ψ u₁) := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero, ← map_sub] at hv
    have hdcomp := fderiv_comp u₁ (dropCoord m).differentiableAt hφ_diff
    rw [(dropCoord m).fderiv] at hdcomp
    change (fderiv ℝ ((dropCoord m) ∘ φ) u₁) (v₁ - v₂) = 0 at hv
    rw [hdcomp, ContinuousLinearMap.comp_apply] at hv
    set w := fderiv ℝ φ u₁ (v₁ - v₂)
    have hw_tan : w ∈ hypersurfaceTangentSpace S x₁ := by
      rw [← hparam.range_fderiv_eq_hypersurfaceTangentSpace]
      exact LinearMap.mem_range_self _ (v₁ - v₂)
    rw [htan_eq x₁ hx₁S, Submodule.mem_orthogonal_singleton_iff_inner_left] at hw_tan
    have hw_eq : w = (w m) • EuclideanSpace.single m 1 := by
      ext i; rcases eq_or_ne i m with rfl | hne
      · simp [EuclideanSpace.single]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hj := congrFun (congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp) hv) j
        simp only [dropCoord_apply, PiLp.zero_apply] at hj
        simp [hj, EuclideanSpace.single, hne]
    rw [hw_eq, real_inner_smul_left, EuclideanSpace.inner_single_left] at hw_tan
    simp only [starRingEnd_apply, star_one, one_mul, mul_eq_zero] at hw_tan
    have hwm : w m = 0 := hw_tan.resolve_right ham
    have hw0 : w = 0 := by rw [hw_eq, hwm, zero_smul]
    rw [← sub_eq_zero]
    exact hinjφ (hw0.trans (map_zero _).symm)
  have hdψ_surj : Function.Surjective (fderiv ℝ ψ u₁) :=
    LinearMap.injective_iff_surjective.1 hdψ_inj
  let eψ : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ u₁).toLinearMap
      ⟨hdψ_inj, hdψ_surj⟩).toContinuousLinearEquiv
  have heψ : (eψ : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) = fderiv ℝ ψ u₁ :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  obtain ⟨Θ, hΘ, hu₁Θ, hΘW, _⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hψ_cd hW hu₁W (by norm_num) heψ
  let U_amb : Set (EuclideanSpace ℝ (Fin (k + 1))) := (dropCoord m) ⁻¹' Θ.target
  have hU_open : IsOpen U_amb := Θ.open_target.preimage (dropCoord m).continuous
  have hx₁U : x₁ ∈ U_amb := by
    change dropCoord m x₁ ∈ Θ.target
    have hψu₁ : Θ u₁ = dropCoord m x₁ := by
      rw [hΘ]; change dropCoord m (φ u₁) = dropCoord m x₁; rw [hφu₁]
    rw [← hψu₁]; exact Θ.map_source hu₁Θ
  rw [nhds_induced]
  refine ⟨U_amb, hU_open.mem_nhds hx₁U, ?_⟩
  rintro ⟨z, hzP⟩ hzU
  change dropCoord m z ∈ Θ.target at hzU
  let u := Θ.symm (dropCoord m z)
  have huW : u ∈ W := hΘW (Θ.map_target hzU)
  have hφu_mem : φ u ∈ S ∩ O := hSO ▸ mem_image_of_mem φ huW
  have hdrop_eq : dropCoord m (φ u) = dropCoord m z := by
    change ψ u = dropCoord m z; rw [← hΘ]; exact Θ.right_inv hzU
  have hz_eq : z = φ u :=
    eq_of_mem_hyperplane_of_dropCoord_eq ham hzP (hS_sub_P hφu_mem.1) hdrop_eq.symm
  change z ∈ S; rw [hz_eq]; exact hφu_mem.1

end AffineHyperplaneCharacterization

end Papers.arxiv_2609_00668
end
