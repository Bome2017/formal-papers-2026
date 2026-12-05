module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Itay Cohen, "Wide Replacement
   Products Meet Gray Codes: Toward Optimal Small-Bias Sets", lipics-ccc-2026-21, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2026.21. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_21.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.SmallBias
public import CslibFrontier.Foundations.Combinatorics.Expander.Perm
public import CslibFrontier.Foundations.Combinatorics.Expander.Lazy
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Walk Bias Reduction, Wide Replacement Product Walks, and Local Invertibility

This module formalizes three components from Cohen and Cohen (LIPIcs CCC 2026), *Wide Replacement
Products Meet Gray Codes: Toward Optimal Small-Bias Sets*:

1. **Lemma 2** (`lemma_2_rozenman_wigderson`): the Rozenman–Wigderson edge-XOR bias reduction
   showing that `S +_G S` is `(ε₀² + λ(G))`-biased when `S` is `ε₀`-biased.
2. **Claim 10** (`claim_10_bias_eq`, `abs_bias_wideWalkXor_le_norm`): the wide replacement product
   walk `wideWalkXor` and its algebraic bias identity `Bias(S_new) = ⟪𝟏, Ŵ 𝟏⟫`, together with the
   operator-norm bias bound.
3. **Local invertibility preservation** (`isLocallyInvertible_ofPerms`, `isLocallyInvertible_lazy`,
   `isLocallyInvertible_pow`, `reindexLabel`, `isLocallyInvertible_reindexLabel`,
   `spectralExpansion_reindexLabel`, `isLocallyInvertible_shearTranslation_lazy_pow`).

## Main definitions

* `Papers.lipics_ccc_2026_21.rwSample`: the Rozenman–Wigderson edge-XOR sample space `S +_G S`.
* `Papers.lipics_ccc_2026_21.wideStep`: one step (`H̃` followed by `Ġ_σ`) of the wide walk.
* `Papers.lipics_ccc_2026_21.wideWalkStates`: sequence of visited states along a wide walk.
* `Papers.lipics_ccc_2026_21.wideWalkXor`: bitwise XOR of outer samples along a `W`-walk.
* `Papers.lipics_ccc_2026_21.reindexLabel`: edge-label reindexing of a `Cslib.RotationMap`.

## Main results

* `Papers.lipics_ccc_2026_21.lemma_2_rozenman_wigderson`: Lemma 2.
* `Papers.lipics_ccc_2026_21.claim_10_bias_eq`: Claim 10 (Equation (14)).
* `Papers.lipics_ccc_2026_21.abs_bias_wideWalkXor_le_norm`: operator-norm bound on walk bias.
* `Papers.lipics_ccc_2026_21.isLocallyInvertible_shearTranslation_lazy_pow`: local invertibility
  of powered lazy shear-translation expanders.
-/

public section

namespace Papers.lipics_ccc_2026_21

open Finset
open scoped BigOperators InnerProductSpace

/-! ### Part A: Lemma 2 — Rozenman–Wigderson Bias Reduction -/

section RozenmanWigderson

/-- The Rozenman–Wigderson edge-XOR sample space `S +_G S`: each dart `(v, d) ∈ V × D`
produces the bitwise XOR `S v + S (G.neighbor v d)`. -/
def rwSample {V D : Type*} {n : ℕ} (G : Cslib.RotationMap V D)
    (S : V → Cslib.BitString n) (e : V × D) : Cslib.BitString n :=
  S e.1 + S (G.neighbor e.1 e.2)

theorem rwSample_apply {V D : Type*} {n : ℕ} (G : Cslib.RotationMap V D)
    (S : V → Cslib.BitString n) (v : V) (d : D) :
    rwSample G S (v, d) = S v + S (G.neighbor v d) := by
  rfl

/-- **Lemma 2** (`paper.md:146–182`): if `S : V → {0, 1}^n` is `ε₀`-biased and `G` is a regular
multigraph on `V` with spectral expansion `λ(G)`, then the edge-XOR sample space `S +_G S` is
`(ε₀² + λ(G))`-biased. -/
theorem lemma_2_rozenman_wigderson {V D : Type*} {n : ℕ}
    [Fintype V] [Nonempty V] [Fintype D] [Nonempty D]
    (G : Cslib.RotationMap V D) (S : V → Cslib.BitString n) {ε₀ : ℝ}
    (hS : Cslib.BitString.IsSmallBias ε₀
      ((Cslib.Probability.PMF.uniformOfFintype V).map S)) :
    Cslib.BitString.IsSmallBias (ε₀ ^ 2 + G.spectralExpansion)
      ((Cslib.Probability.PMF.uniformOfFintype (V × D)).map (rwSample G S)) := by
  intro T hT
  let π : V → ℝ := fun v ↦ Cslib.BitString.chi ℝ T (S v)
  let εT : ℝ := 𝔼 v : V, π v
  let πPerp : V → ℝ := fun v ↦ π v - εT
  have hεT : |εT| ≤ ε₀ := by
    simpa [εT, π, Cslib.BitString.bias_uniformOfFintype_map] using hS T hT
  have hεT_sq : εT ^ 2 ≤ ε₀ ^ 2 := by
    calc εT ^ 2 = |εT| ^ 2 := (sq_abs εT).symm
      _ ≤ ε₀ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hεT 2
  have hPerp_exp : 𝔼 v : V, πPerp v = 0 := by
    simp [πPerp, εT, Finset.expect_sub_distrib]
  have hwalk_eq : G.walk π = fun v ↦ εT + G.walk πPerp v := by
    have hπ : π = (fun _ ↦ εT) + πPerp := by
      ext v
      simp [πPerp]
    rw [hπ, map_add, G.walk_const]
    rfl
  have hbias :
      Cslib.BitString.bias
          ((Cslib.Probability.PMF.uniformOfFintype (V × D)).map (rwSample G S)) T =
        εT ^ 2 + 𝔼 v : V, πPerp v * G.walk πPerp v := by
    rw [Cslib.BitString.bias_uniformOfFintype_map, Fintype.expect_prod_type]
    have h1 : (𝔼 v : V, 𝔼 d : D, Cslib.BitString.chi ℝ T (rwSample G S (v, d))) =
        𝔼 v : V, π v * G.walk π v := by
      refine Finset.expect_congr rfl fun v _ ↦ ?_
      simp only [rwSample_apply, Cslib.BitString.chi_add, G.walk_apply, π, Finset.mul_expect]
    rw [h1]
    have h2 : (𝔼 v : V, π v * G.walk π v) =
        𝔼 v : V, (εT ^ 2 + εT * G.walk πPerp v + εT * πPerp v + πPerp v * G.walk πPerp v) := by
      refine Finset.expect_congr rfl fun v _ ↦ ?_
      have hv : π v = εT + πPerp v := by simp [πPerp]
      rw [hwalk_eq, hv]
      ring
    rw [h2]
    simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      hPerp_exp, G.expect_walk_eq_zero hPerp_exp, mul_zero, add_zero]
  have hPerp_sq : 𝔼 v : V, πPerp v ^ 2 ≤ 1 := by
    have hsq : (𝔼 v : V, πPerp v ^ 2) = 1 - εT ^ 2 := by
      have hpt : ∀ v : V, πPerp v ^ 2 = 1 - 2 * εT * π v + εT ^ 2 := fun v ↦ by
        have hπsq : π v * π v = 1 := Cslib.BitString.chi_mul_self T (S v)
        dsimp only [πPerp]
        nlinarith
      calc (𝔼 v : V, πPerp v ^ 2)
          = 𝔼 v : V, (1 - 2 * εT * π v + εT ^ 2) := Finset.expect_congr rfl fun v _ ↦ hpt v
        _ = 1 - 2 * εT * (𝔼 v : V, π v) + εT ^ 2 := by
            simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib,
              Fintype.expect_const, mul_assoc, ← Finset.mul_expect]
        _ = 1 - εT ^ 2 := by dsimp only [εT]; ring
    rw [hsq]
    nlinarith [sq_nonneg εT]
  have hspec : |𝔼 v : V, πPerp v * G.walk πPerp v| ≤ G.spectralExpansion := by
    calc |𝔼 v : V, πPerp v * G.walk πPerp v|
        ≤ G.spectralExpansion * 𝔼 v : V, πPerp v ^ 2 := G.abs_expect_mul_walk_le hPerp_exp
      _ ≤ G.spectralExpansion * 1 :=
          mul_le_mul_of_nonneg_left hPerp_sq G.spectralExpansion_nonneg
      _ = G.spectralExpansion := mul_one _
  rw [hbias]
  calc |εT ^ 2 + 𝔼 v : V, πPerp v * G.walk πPerp v|
      ≤ |εT ^ 2| + |𝔼 v : V, πPerp v * G.walk πPerp v| := abs_add_le _ _
    _ = εT ^ 2 + |𝔼 v : V, πPerp v * G.walk πPerp v| := by rw [abs_of_nonneg (sq_nonneg εT)]
    _ ≤ ε₀ ^ 2 + G.spectralExpansion := add_le_add hεT_sq hspec

end RozenmanWigderson

/-! ### Part B: Claim 10 — Wide Replacement Product Walk & Algebraic Bias Identity -/

section WideWalk

variable {V Λ ι : Type*} {s n : ℕ}

/-- One step of the wide replacement product walk along register index `σ` and Cayley step `j`:
first apply the intra-cloud Cayley shift `h ↦ h + gen j`, then apply the inter-cloud rotation
`Ġ_σ` on `(g, h₁ σ)`. -/
def wideStep [AddGroup Λ] (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (σ : Fin s) (j : ι) (p : V × (Fin s → Λ)) : V × (Fin s → Λ) :=
  let h₁ := p.2 + gen j
  let q := G.rot (p.1, h₁ σ)
  (q.1, Function.update h₁ σ q.2)

theorem wideStep_apply [AddGroup Λ] (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (σ : Fin s) (j : ι) (g : V) (h : Fin s → Λ) :
    wideStep G gen σ j (g, h) =
      ((G.rot (g, (h + gen j) σ)).1, Function.update (h + gen j) σ (G.rot (g, (h + gen j) σ)).2) :=
  by rfl

/-- The sequence of states `(g₁, h₂), …, (g_k, h_{2k})` visited by executing `steps` in order
from initial state `p` with Cayley steps `c : Fin steps.length → ι`. -/
def wideWalkStates [AddGroup Λ] (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) :
    (steps : List (Fin s)) → V × (Fin s → Λ) → (Fin steps.length → ι) →
      Fin steps.length → V × (Fin s → Λ)
  | [], _, _ => Fin.elim0
  | σ :: rest, p, c =>
      let p' := wideStep G gen σ (c 0) p
      Fin.cons p' (wideWalkStates G gen rest p' (Fin.tail c))

/-- The wide replacement product sample space (`paper.md:676–682`) for a word `w = [σ_k, …, σ_1]`
(in right-to-left operator order): executing `w.reverse = [σ_1, …, σ_k]` from `(g₀, h₀)` with
Cayley steps `c : Fin w.length → ι`, output the bitwise XOR of `outer g_j` over all `|w|` visited
vertices `g_1, …, g_{|w|}`. -/
def wideWalkXor [AddGroup Λ] (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (outer : V → Cslib.BitString n) (w : List (Fin s))
    (seed : V × (Fin s → Λ) × (Fin w.length → ι)) : Cslib.BitString n :=
  ∑ j : Fin w.reverse.length,
    outer (wideWalkStates G gen w.reverse (seed.1, seed.2.1)
      (seed.2.2 ∘ Fin.cast w.length_reverse) j).1

/-- The inter-cloud rotation `opG G σ` is self-adjoint on `WideSpace V Λ s`. -/
private theorem inner_opG_left [Fintype V] [Fintype Λ] (G : Cslib.RotationMap V Λ) (σ : Fin s)
    (u v : WideSpace V Λ s) :
    ⟪opG G σ u, v⟫_ℝ = ⟪u, opG G σ v⟫_ℝ := by
  let rotAt : V × (Fin s → Λ) → V × (Fin s → Λ) := fun p ↦
    let q := G.rot (p.1, p.2 σ)
    (q.1, Function.update p.2 σ q.2)
  have hrotAt : Function.Involutive rotAt := by
    rintro ⟨g, x⟩
    simp only [rotAt, Function.update_self, Prod.mk.eta, G.rot_rot, Function.update_idem,
      Function.update_eq_self]
  have hopG (w : WideSpace V Λ s) (p : V × (Fin s → Λ)) : opG G σ w p = w (rotAt p) := by
    rcases p with ⟨g, x⟩
    exact opG_apply G σ w g x
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine (Fintype.sum_bijective rotAt hrotAt.bijective _ _ fun p ↦ ?_).symm
  rw [hopG u (rotAt p), hopG v p, hrotAt p]

/-- The cloud-level noise operator `opPi π` is self-adjoint on `WideSpace V Λ s`. -/
private theorem inner_opPi_left [Fintype V] [Fintype Λ] (π : V → ℝ) (u v : WideSpace V Λ s) :
    ⟪opPi π u, v⟫_ℝ = ⟪u, opPi π v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨g, x⟩
  rw [opPi_apply, opPi_apply]
  ring

/-- The intra-cloud Cayley walk operator `opH gen` is self-adjoint on `WideSpace V Λ s` whenever
the generating multiset `gen` is closed under negation via an involution `inv`. -/
private theorem inner_opH_left [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (gen : ι → Fin s → Λ) (inv : ι → ι) (hinv : Function.Involutive inv)
    (hneg : ∀ j, gen (inv j) = -gen j) (u v : WideSpace V Λ s) :
    ⟪opH gen u, v⟫_ℝ = ⟪u, opH gen v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hL :
      ∑ p : V × (Fin s → Λ), v p * opH gen u p =
        ∑ p : V × (Fin s → Λ), v p * (𝔼 j : ι, u (p.1, p.2 + gen j)) := by
    refine Finset.sum_congr rfl fun ⟨g, x⟩ _ ↦ ?_
    rw [opH_apply]
  have hR :
      ∑ p : V × (Fin s → Λ), opH gen v p * u p =
        ∑ p : V × (Fin s → Λ), (𝔼 j : ι, v (p.1, p.2 + gen j)) * u p := by
    refine Finset.sum_congr rfl fun ⟨g, x⟩ _ ↦ ?_
    rw [opH_apply]
  rw [hL, hR]
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, div_mul_eq_mul_div, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p j ↦ v (p.1, p.2 + gen j) * u p)]
  refine (Fintype.sum_bijective inv hinv.bijective _ _ fun j ↦ ?_).symm
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addRight (gen j)) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight, hneg j, add_neg_cancel_right]

private noncomputable def walkExpectVec [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (outer : V → Cslib.BitString n) (T : Finset (Fin n)) (steps : List (Fin s)) :
    WideSpace V Λ s :=
  WithLp.toLp 2 fun p ↦
    𝔼 c : Fin steps.length → ι,
      Cslib.BitString.chi ℝ T
        (∑ j : Fin steps.length, outer (wideWalkStates G gen steps p c j).1)

private theorem walkExpectVec_nil [AddGroup Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (outer : V → Cslib.BitString n) (T : Finset (Fin n)) (p : V × (Fin s → Λ)) :
    walkExpectVec G gen outer T [] p = 1 := by
  simp [walkExpectVec]

private theorem walkExpectVec_cons [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ)
    (outer : V → Cslib.BitString n) (T : Finset (Fin n)) (σ : Fin s) (rest : List (Fin s)) :
    walkExpectVec G gen outer T (σ :: rest) =
      opH gen (opG G σ (opPi (fun v ↦ Cslib.BitString.chi ℝ T (outer v))
        (walkExpectVec G gen outer T rest))) := by
  ext ⟨g, h⟩
  dsimp only [walkExpectVec, WithLp.ofLp_toLp]
  change (𝔼 c : Fin (rest.length + 1) → ι,
      Cslib.BitString.chi ℝ T
        (∑ j : Fin (rest.length + 1), outer (wideWalkStates G gen (σ :: rest) (g, h) c j).1)) =
    opH gen (opG G σ (opPi (fun v ↦ Cslib.BitString.chi ℝ T (outer v))
      (walkExpectVec G gen outer T rest))) (g, h)
  rw [Fin.expect_univ_cons]
  rw [opH_apply]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [opG_apply, opPi_apply]
  rw [← wideStep_apply G gen σ j g h]
  dsimp only [walkExpectVec, WithLp.ofLp_toLp]
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun c' _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [wideWalkStates, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons,
    Cslib.BitString.chi_add]
  rfl

private theorem inner_walkExpectVec [AddGroup Λ] [Fintype V] [Fintype Λ] [Fintype ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    (outer : V → Cslib.BitString n) (T : Finset (Fin n)) (steps : List (Fin s))
    (u : WideSpace V Λ s) :
    ⟪u, walkExpectVec G gen outer T steps⟫_ℝ =
      ⟪wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) steps.reverse u,
        walkExpectVec G gen outer T []⟫_ℝ := by
  induction steps generalizing u with
  | nil => simp
  | cons σ rest ih =>
    rw [walkExpectVec_cons, ← inner_opH_left gen inv hinv hneg, ← inner_opG_left,
      ← inner_opPi_left]
    have hlet : opPi (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) (opG G σ (opH gen u)) =
        letterOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) σ u := by
      simp only [letterOp_eq, ContinuousLinearMap.comp_apply]
    rw [hlet, ih, List.reverse_cons, wordOp_append]
    simp [ContinuousLinearMap.comp_apply]

/-- **Claim 10** (`paper.md:698–703`, Equation (14)): for every word `w` over `Fin s` and every
parity test `T`, the bias of the wide replacement product walk sample space `wideWalkXor` equals
`⟪𝟏, Ŵ 𝟏⟫`. -/
theorem claim_10_bias_eq [AddGroup Λ] [Fintype V] [Nonempty V] [Fintype Λ] [Nonempty Λ]
    [Fintype ι] [Nonempty ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    (outer : V → Cslib.BitString n) (w : List (Fin s)) (T : Finset (Fin n)) :
    Cslib.BitString.bias
        ((Cslib.Probability.PMF.uniformOfFintype _).map (wideWalkXor G gen outer w)) T =
      ⟪unitAllOnes V Λ s,
        wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w (unitAllOnes V Λ s)⟫_ℝ := by
  set N : ℝ := (Fintype.card (V × (Fin s → Λ)) : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hunit : unitAllOnes V Λ s = (Real.sqrt N)⁻¹ • walkExpectVec G gen outer T [] := by
    ext p
    simp [unitAllOnes_apply, walkExpectVec_nil, N]
  have hinner :
      ⟪unitAllOnes V Λ s,
          wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w (unitAllOnes V Λ s)⟫_ℝ =
        N⁻¹ * ⟪walkExpectVec G gen outer T [], walkExpectVec G gen outer T w.reverse⟫_ℝ := by
    rw [real_inner_comm]
    have hkey := inner_walkExpectVec G gen inv hinv hneg outer T w.reverse
      (walkExpectVec G gen outer T [])
    rw [List.reverse_reverse] at hkey
    rw [hunit, map_smul, inner_smul_left, inner_smul_right, ← hkey]
    simp only [conj_trivial]
    have hsq : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = N⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
    rw [← mul_assoc, hsq]
  rw [hinner]
  have hinner_eval :
      N⁻¹ * ⟪walkExpectVec G gen outer T [], walkExpectVec G gen outer T w.reverse⟫_ℝ =
        𝔼 p : V × (Fin s → Λ), walkExpectVec G gen outer T w.reverse p := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
    congr 1
    simp only [dotProduct, star_trivial, walkExpectVec_nil, mul_one]
  rw [hinner_eval]
  rw [Cslib.BitString.bias_uniformOfFintype_map]
  have hprod :
      (𝔼 seed : V × (Fin s → Λ) × (Fin w.length → ι),
          Cslib.BitString.chi ℝ T (wideWalkXor G gen outer w seed)) =
        𝔼 p : V × (Fin s → Λ), 𝔼 c : Fin w.length → ι,
          Cslib.BitString.chi ℝ T (wideWalkXor G gen outer w (p.1, p.2, c)) := by
    rw [Fintype.expect_prod_type, Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun g _ ↦ ?_
    rw [Fintype.expect_prod_type]
  rw [hprod]
  refine Finset.expect_congr rfl fun p _ ↦ ?_
  dsimp only [walkExpectVec, WithLp.ofLp_toLp, wideWalkXor]
  let e : (Fin w.length → ι) ≃ (Fin w.reverse.length → ι) :=
    Equiv.arrowCongr (finCongr w.length_reverse.symm) (Equiv.refl ι)
  refine Fintype.expect_equiv e _ _ fun c ↦ ?_
  congr 2

/-- Operator-norm corollary of Claim 10: the absolute bias of `wideWalkXor` at any test `T` is
at most `‖wordOp G gen (fun v ↦ chi ℝ T (outer v)) w‖`. -/
theorem abs_bias_wideWalkXor_le_norm [AddGroup Λ] [Fintype V] [Nonempty V] [Fintype Λ]
    [Nonempty Λ] [Fintype ι] [Nonempty ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    (outer : V → Cslib.BitString n) (w : List (Fin s)) (T : Finset (Fin n)) :
    |Cslib.BitString.bias
        ((Cslib.Probability.PMF.uniformOfFintype _).map (wideWalkXor G gen outer w)) T| ≤
      ‖wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w‖ := by
  rw [claim_10_bias_eq G gen inv hinv hneg outer w T]
  calc |⟪unitAllOnes V Λ s,
          wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w (unitAllOnes V Λ s)⟫_ℝ|
      ≤ ‖unitAllOnes V Λ s‖ *
          ‖wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w (unitAllOnes V Λ s)‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖unitAllOnes V Λ s‖ *
          (‖wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w‖ *
            ‖unitAllOnes V Λ s‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w‖ := by
        rw [norm_unitAllOnes]
        ring

/-- Small-bias corollary of Claim 10: if `‖Ŵ‖ ≤ ε` for every nonempty parity test `T`, then the
wide replacement product walk sample space `wideWalkXor` is `ε`-biased. -/
theorem isSmallBias_wideWalkXor_of_norm_le [AddGroup Λ] [Fintype V] [Nonempty V] [Fintype Λ]
    [Nonempty Λ] [Fintype ι] [Nonempty ι]
    (G : Cslib.RotationMap V Λ) (gen : ι → Fin s → Λ) (inv : ι → ι)
    (hinv : Function.Involutive inv) (hneg : ∀ j, gen (inv j) = -gen j)
    (outer : V → Cslib.BitString n) (w : List (Fin s)) {ε : ℝ}
    (hbound : ∀ T : Finset (Fin n), T.Nonempty →
      ‖wordOp G gen (fun v ↦ Cslib.BitString.chi ℝ T (outer v)) w‖ ≤ ε) :
    Cslib.BitString.IsSmallBias ε
      ((Cslib.Probability.PMF.uniformOfFintype _).map (wideWalkXor G gen outer w)) := fun T hT ↦
  (abs_bias_wideWalkXor_le_norm G gen inv hinv hneg outer w T).trans (hbound T hT)

end WideWalk

/-! ### Part C: Local Invertibility Preservation for `Cslib.RotationMap` -/

section LocalInvertibilityPreservation

/-- Any permutation multigraph `Cslib.RotationMap.ofPerms σ` is locally invertible, with
involution `(k, b) ↦ (k, !b)` on edge labels. -/
theorem isLocallyInvertible_ofPerms {V K : Type*} (σ : K → Equiv.Perm V) :
    IsLocallyInvertible (Cslib.RotationMap.ofPerms σ) := by
  rw [isLocallyInvertible_iff]
  refine ⟨fun p ↦ (p.1, !p.2), fun v p ↦ ?_⟩
  rcases p with ⟨k, _ | _⟩ <;> rfl

/-- The lazy graph `G.lazy` preserves local invertibility. -/
theorem isLocallyInvertible_lazy {V D : Type*} {G : Cslib.RotationMap V D}
    (hG : IsLocallyInvertible G) :
    IsLocallyInvertible G.lazy := by
  rw [isLocallyInvertible_iff] at hG ⊢
  obtain ⟨φ, hφ⟩ := hG
  refine ⟨Sum.map φ id, fun v d ↦ ?_⟩
  rcases d with d | d
  · simp [Cslib.RotationMap.rot_lazy_inl, hφ]
  · simp [Cslib.RotationMap.rot_lazy_inr]

/-- Every graph power `G.pow t` preserves local invertibility, with label involution reversing
the step tuple and applying `φ` coordinatewise. -/
theorem isLocallyInvertible_pow {V D : Type*} {G : Cslib.RotationMap V D}
    (hG : IsLocallyInvertible G) (t : ℕ) :
    IsLocallyInvertible (G.pow t) := by
  rw [isLocallyInvertible_iff] at hG ⊢
  obtain ⟨φ, hφ⟩ := hG
  refine ⟨fun k i ↦ φ (k i.rev), ?_⟩
  induction t with
  | zero =>
    intro v k
    ext i
    exact Fin.elim0 i
  | succ t ih =>
    intro v k
    rw [Cslib.RotationMap.rot_pow_succ]
    dsimp only
    rw [ih, hφ]
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp only [Fin.snoc_castSucc, Fin.tail, Fin.rev_castSucc]

/-- Relabel the edge labels of a rotation map `G` along an equivalence `e : D ≃ D'`. -/
def reindexLabel {V D D' : Type*} (G : Cslib.RotationMap V D) (e : D ≃ D') :
    Cslib.RotationMap V D' where
  rot p := Prod.map id e (G.rot (p.1, e.symm p.2))
  rot_involutive p := by
    simp only [Prod.map_fst, Prod.map_snd, id_eq, Equiv.symm_apply_apply, Prod.mk.eta, G.rot_rot,
      Prod.map_apply, Equiv.apply_symm_apply]

theorem reindexLabel_rot {V D D' : Type*} (G : Cslib.RotationMap V D) (e : D ≃ D')
    (p : V × D') :
    (reindexLabel G e).rot p = Prod.map id e (G.rot (p.1, e.symm p.2)) := by
  rfl

theorem reindexLabel_neighbor {V D D' : Type*} (G : Cslib.RotationMap V D) (e : D ≃ D')
    (v : V) (d' : D') :
    (reindexLabel G e).neighbor v d' = G.neighbor v (e.symm d') := by
  rfl

/-- Relabelling edge labels preserves the walk operator. -/
theorem walk_reindexLabel {V D D' : Type*} [Fintype D] [Fintype D']
    (G : Cslib.RotationMap V D) (e : D ≃ D') :
    (reindexLabel G e).walk = G.walk := by
  ext f v
  simp only [Cslib.RotationMap.walk_apply, reindexLabel_neighbor]
  exact Fintype.expect_equiv e.symm _ _ fun _ ↦ rfl

/-- Relabelling edge labels preserves spectral expansion. -/
theorem spectralExpansion_reindexLabel {V D D' : Type*} [Fintype V] [Fintype D] [Fintype D']
    (G : Cslib.RotationMap V D) (e : D ≃ D') :
    (reindexLabel G e).spectralExpansion = G.spectralExpansion :=
  Cslib.RotationMap.spectralExpansion_eq_of_walk_eq (walk_reindexLabel G e)

/-- Relabelling edge labels along an equivalence preserves local invertibility. -/
theorem isLocallyInvertible_reindexLabel {V D D' : Type*} {G : Cslib.RotationMap V D}
    (hG : IsLocallyInvertible G) (e : D ≃ D') :
    IsLocallyInvertible (reindexLabel G e) := by
  rw [isLocallyInvertible_iff] at hG ⊢
  obtain ⟨φ, hφ⟩ := hG
  refine ⟨fun d' ↦ e (φ (e.symm d')), fun v d' ↦ ?_⟩
  simp only [reindexLabel_rot, Prod.map_snd, hφ]

/-- Every power of the lazy shear-translation expander is locally invertible. -/
theorem isLocallyInvertible_shearTranslation_lazy_pow (m r : ℕ) :
    IsLocallyInvertible (((Cslib.RotationMap.shearTranslation m).lazy).pow r) :=
  isLocallyInvertible_pow
    (isLocallyInvertible_lazy
      (isLocallyInvertible_ofPerms (Cslib.RotationMap.shearTranslationMove m))) r

end LocalInvertibilityPreservation

end Papers.lipics_ccc_2026_21
