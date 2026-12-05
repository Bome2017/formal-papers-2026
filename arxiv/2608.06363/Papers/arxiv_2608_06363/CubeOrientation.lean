module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06363.CubeIsoperimetry
public import PaperLib.Combinatorics.Digraph.Basic

import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Cube Orientation and Leave-One-Out Risk Bound (`arXiv:2608.06363v1`)

Formalization of the Hall-condition cube orientation bound, canonical cube orientation,
leave-one-out prediction rule (`\Cref{alg:loo}`), and empirical leave-one-out risk bound
(`\Cref{thm:loo}`, `\eqref{eq:orientation-main}`, and `\eqref{eq:loo-main}`) from Section 2.1 of
*An Optimal Agnostic PAC Algorithm* (`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.exists_isOrientationOf_outDegree_le_iff`:
  Hall/Hakimi criterion for an upper-bounded outdegree orientation of a finite simple graph.
- `Papers.arxiv_2608_06363.card_inducedCubeEdges_le_sum_ceil`,
  `Papers.arxiv_2608_06363.exists_cubeOrientation_outDegree_le`,
  `Papers.arxiv_2608_06363.cubeOrientation`,
  `Papers.arxiv_2608_06363.isOrientationOf_cubeOrientation`,
  `Papers.arxiv_2608_06363.outDegree_cubeOrientation_le`:
  existence and deterministic selection of a cube orientation with outdegree bound
  `\eqref{eq:orientation-main}`.
- `Papers.arxiv_2608_06363.looPredict`, `Papers.arxiv_2608_06363.looPredict_update`,
  `Papers.arxiv_2608_06363.looPredict_ne_iff_adj`,
  `Papers.arxiv_2608_06363.card_filter_looPredict_ne_eq_outDegree`,
  `Papers.arxiv_2608_06363.cubeLooPred`, `Papers.arxiv_2608_06363.cubeLooPred_update`,
  `Papers.arxiv_2608_06363.cubeLooEmpRisk`,
  `Papers.arxiv_2608_06363.looEmpRisk_traceClass_le`:
  leave-one-out edge prediction rule and empirical risk bound `\eqref{eq:loo-main}`.

## Source correspondence

Corresponds to lines 450–651 (`\Cref{thm:loo}`, `\eqref{eq:orientation-main}`,
`\Cref{alg:loo}`, `\eqref{eq:loo-main}`) of `main.tex`
(`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Finset Real
open scoped BigOperators

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Hall/Hakimi Criterion for Upper-Bounded Outdegree Orientations -/

section HakimiOutDegree

/-- **Upper-bounded outdegree Hakimi/Hall criterion**: a finite simple graph `G` admits a digraph
orientation `D` with `D.outDegree v ≤ b v` at every vertex `v` if and only if every vertex
subset `S` has at most `∑ v ∈ S, b v` induced edges. -/
theorem exists_isOrientationOf_outDegree_le_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ b v) ↔
      ∀ S : Finset V, #(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, b v := by
  classical
  constructor
  · rintro ⟨D, hD, hb⟩ S
    have hDS := hD.induce (S : Set V)
    calc
      #(G.induce (S : Set V)).edgeFinset
          = (D.induce (S : Set V)).arcCount := hDS.arcCount_eq_card_edgeFinset.symm
      _ = ∑ v : (S : Set V), (D.induce (S : Set V)).outDegree v :=
        (D.induce (S : Set V)).sum_outDegree_eq_arcCount.symm
      _ ≤ ∑ v : (S : Set V), D.outDegree v.1 := Finset.sum_le_sum fun v _ ↦ by
        rw [Digraph.outDegree_def, Digraph.outDegree_def]
        refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le ?_
        exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact Digraph.induce_adj.mp hu)
          (Set.toFinite _)
      _ = ∑ v ∈ S, D.outDegree v := Finset.sum_coe_sort S (fun v ↦ D.outDegree v)
      _ ≤ ∑ v ∈ S, b v := Finset.sum_le_sum fun v _ ↦ hb v
  · intro hsub
    let hE : Fintype (Graph.ofSimpleGraph G).edgeSet := inferInstanceAs (Fintype G.edgeSet)
    have hiff := @Graph.exists_orientation_outdegree_le_iff V (Sym2 V) (Graph.ofSimpleGraph G)
      hE inferInstance (fun x ↦ b x.1)
    have h2 : ∀ S' : Finset (Graph.ofSimpleGraph G).vertexSet,
        #(@Graph.internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S') ≤ ∑ x ∈ S', b x.1 := by
      intro S'
      let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsumS : ∑ v ∈ S, b v = ∑ x ∈ S', b x.1 := by simp [S]
      rw [← hsumS]
      refine le_trans ?_ (hsub S)
      rw [SimpleGraph.edgeFinset_card, ← @Finset.card_univ (G.induce (S : Set V)).edgeSet]
      refine (Finset.card_bij
        (fun (e : (G.induce (S : Set V)).edgeSet) _ ↦
          (⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨e, he⟩; induction e with | h u v =>
              exact (G.mem_edgeSet).mpr ((G.induce (S : Set V)).mem_edgeSet.mp he)⟩ :
            (Graph.ofSimpleGraph G).edgeSet))
        (fun ⟨e, he⟩ _ ↦ by
          rw [@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE]
          induction e with | h u v =>
            have huv : G.Adj u.1 v.1 := (G.induce (S : Set V)).mem_edgeSet.mp he
            obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.2)
            obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.2)
            have hu_val : u'.1 = u.1 := hu_eq
            have hv_val : v'.1 = v.1 := hv_eq
            exact ⟨u', hu', v', hv', by
              change s(u.1, v.1) = s(u'.1, v'.1) ∧ _; rw [hu_val, hv_val]
              exact ⟨rfl, (G.mem_edgeSet).mpr huv⟩⟩)
        (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h ↦
          Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h)))
        (fun e he ↦ by
          obtain ⟨x, hx, y, hy, hlink⟩ :=
            (@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S' e).mp he
          rw [Graph.ofSimpleGraph_isLink] at hlink
          have hxS : x.1 ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx)
          have hyS : y.1 ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy)
          have huv : G.Adj x.1 y.1 := (G.mem_edgeSet).mp (hlink.1 ▸ hlink.2)
          exact ⟨⟨s(⟨x.1, hxS⟩, ⟨y.1, hyS⟩), (G.induce (S : Set V)).mem_edgeSet.mpr huv⟩,
            Finset.mem_univ _, Subtype.ext hlink.1.symm⟩)).symm.le
    obtain ⟨o, ho⟩ := hiff.2 h2
    refine ⟨Digraph.ofGraphOrientation o, Digraph.isOrientationOf_ofGraphOrientation o, fun v ↦ ?_⟩
    rw [Digraph.outDegree_ofGraphOrientation]
    exact ho ⟨v, Set.mem_univ v⟩

end HakimiOutDegree

/-! ### 2. Cube Orientation Existence and Canonical Selection -/

section CubeOrientation

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma abs_inv_sqrt_sub_le {c x y : ℝ} (hc : 0 < c) (hcx : c ≤ x) (hcy : c ≤ y)
    (hxy : |x - y| ≤ 1) :
    |1 / √x - 1 / √y| ≤ (1 / (2 * c)) * min (1 / √x) (1 / √y) := by
  have aux : ∀ {a b : ℝ}, c ≤ a → a ≤ b → b ≤ a + 1 →
      |1 / √a - 1 / √b| ≤ (1 / (2 * c)) * min (1 / √a) (1 / √b) := by
    intro a b hca hab hba
    have ha0 : 0 < a := hc.trans_le hca
    have hb0 : 0 < b := ha0.trans_le hab
    have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
    have hsb : 0 < √b := Real.sqrt_pos.mpr hb0
    have hinv_le : 1 / √b ≤ 1 / √a := one_div_le_one_div_of_le hsa (Real.sqrt_le_sqrt hab)
    rw [abs_of_nonneg (sub_nonneg.mpr hinv_le), min_eq_right hinv_le]
    have hsqrt_le : √b ≤ (1 + 1 / (2 * c)) * √a := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + 1 / (2 * c)) * √a)]
      refine Real.sqrt_le_sqrt ?_
      have hsq : ((1 + 1 / (2 * c)) * √a) ^ 2 =
          a + (1 / c) * a + (1 / (2 * c)) ^ 2 * a := by
        rw [mul_pow, Real.sq_sqrt ha0.le]
        field_simp [hc.ne']
        ring
      have hca' : 1 ≤ (1 / c) * a := by
        calc
          (1 : ℝ) = (1 / c) * c := by field_simp [hc.ne']
          _ ≤ (1 / c) * a := mul_le_mul_of_nonneg_left hca (by positivity)
      rw [hsq]
      linarith [show (0 : ℝ) ≤ (1 / (2 * c)) ^ 2 * a by positivity]
    have hdiv : 1 / √a ≤ (1 + 1 / (2 * c)) * (1 / √b) := by
      calc
        1 / √a = √b / (√a * √b) := by field_simp [hsa.ne', hsb.ne']
        _ ≤ ((1 + 1 / (2 * c)) * √a) / (√a * √b) := by gcongr
        _ = (1 + 1 / (2 * c)) * (1 / √b) := by field_simp [hsa.ne', hsb.ne']
    linarith
  rcases le_total x y with hle | hle
  · exact aux hcx hle (by linarith [(abs_le.mp hxy).1])
  · rw [abs_sub_comm, min_comm]
    exact aux hcy hle (by linarith [(abs_le.mp hxy).2])

private lemma weighted_add_recip_le {w₁ w₂ r₁ r₂ δ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hr : |r₁ - r₂| ≤ δ * min r₁ r₂) (hδ : 0 ≤ δ) :
    r₁ + r₂ ≤ (2 + δ) * (w₁ * r₁ + w₂ * r₂) := by
  have hw_abs : |w₂ - w₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmin_le : min r₁ r₂ ≤ w₁ * r₁ + w₂ * r₂ := by
    have h1 : w₁ * min r₁ r₂ ≤ w₁ * r₁ := mul_le_mul_of_nonneg_left (min_le_left r₁ r₂) hw₁
    have h2 : w₂ * min r₁ r₂ ≤ w₂ * r₂ := mul_le_mul_of_nonneg_left (min_le_right r₁ r₂) hw₂
    calc
      min r₁ r₂ = (w₁ + w₂) * min r₁ r₂ := by rw [hw, one_mul]
      _ = w₁ * min r₁ r₂ + w₂ * min r₁ r₂ := add_mul _ _ _
      _ ≤ w₁ * r₁ + w₂ * r₂ := add_le_add h1 h2
  have hprod : (w₂ - w₁) * (r₁ - r₂) ≤ δ * (w₁ * r₁ + w₂ * r₂) := by
    calc
      (w₂ - w₁) * (r₁ - r₂) ≤ |(w₂ - w₁) * (r₁ - r₂)| := le_abs_self _
      _ = |w₂ - w₁| * |r₁ - r₂| := abs_mul _ _
      _ ≤ 1 * (δ * min r₁ r₂) := mul_le_mul hw_abs hr (abs_nonneg _) zero_le_one
      _ = δ * min r₁ r₂ := one_mul _
      _ ≤ δ * (w₁ * r₁ + w₂ * r₂) := mul_le_mul_of_nonneg_left hmin_le hδ
  have hid : r₁ + r₂ = 2 * (w₁ * r₁ + w₂ * r₂) + (w₂ - w₁) * (r₁ - r₂) := by
    calc
      r₁ + r₂ = (w₁ + w₂) * (r₁ + r₂) := by rw [hw, one_mul]
      _ = 2 * (w₁ * r₁ + w₂ * r₂) + (w₂ - w₁) * (r₁ - r₂) := by ring
  linarith

/-- **Hall/cut inequality for the Boolean cube**: if `1 ≤ d`, `hℱ : ℱ.Nonempty`, and
`HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d`, then every finite vertex subset `U ⊆ (P → ℤˣ)` has at
most `∑ v ∈ U, ⌈cubeDist ℱ hℱ v + 120 * √(d * (cubeDist ℱ hℱ v + 3601 * d))⌉` induced edges. -/
theorem card_inducedCubeEdges_le_sum_ceil {P : Type*} [Fintype P]
    {d : ℕ} (hd : 1 ≤ d) {ℱ : Finset (P → ℤˣ)} (hℱ : ℱ.Nonempty)
    (hvc : HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d) (U : Finset (P → ℤˣ)) :
    ((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card ≤
      ∑ v ∈ U, Nat.ceil ((cubeDist ℱ hℱ v : ℝ) +
        120 * √((d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d))) := by
  classical
  let ρ : (P → ℤˣ) → ℝ := fun v ↦ (cubeDist ℱ hℱ v : ℝ)
  let a : (P → ℤˣ) → ℝ := fun v ↦ ρ v + 3601 * (d : ℝ)
  let degU : (P → ℤˣ) → ℝ := fun v ↦ ((inducedCubeDirs U v).card : ℝ)
  let w : (P → ℤˣ) → P → ℝ := fracOrientationWeight ℱ hℱ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc_pos : (0 : ℝ) < 3601 * (d : ℝ) := by positivity
  have ha_ge : ∀ v : P → ℤˣ, 3601 * (d : ℝ) ≤ a v := fun v ↦ by
    dsimp only [a, ρ]
    linarith [show (0 : ℝ) ≤ (cubeDist ℱ hℱ v : ℝ) by positivity]
  have ha_pos : ∀ v : P → ℤˣ, 0 < a v := fun v ↦ hc_pos.trans_le (ha_ge v)
  have hsa_pos : ∀ v : P → ℤˣ, 0 < √(a v) := fun v ↦ Real.sqrt_pos.mpr (ha_pos v)
  have hsum_w : ∀ v : P → ℤˣ, ∑ p ∈ inducedCubeDirs U v, w v p ≤
      ρ v + 60 * √((d : ℝ) * degU v) := fun v ↦
    (sum_fracOrientationWeight_le ℱ hℱ v (inducedCubeDirs U v)).trans
      (add_le_add_right (cubeRadWidth_le_sixty_sqrt ℱ hℱ hd hvc (inducedCubeDirs U v)) _)
  have hamgm : ∀ v : P → ℤˣ,
      60 * √((d : ℝ) * degU v) ≤ 3601 * (d : ℝ) + (900 / 3601 : ℝ) * degU v := fun v ↦ by
    let x : ℝ := √(3601 * (d : ℝ))
    let y : ℝ := √((900 / 3601 : ℝ) * degU v)
    have hsq : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hx2 : x ^ 2 = 3601 * (d : ℝ) := Real.sq_sqrt (by positivity)
    have hy2 : y ^ 2 = (900 / 3601 : ℝ) * degU v := Real.sq_sqrt (by positivity)
    have hxy : 2 * (x * y) = 60 * √((d : ℝ) * degU v) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : (3601 * (d : ℝ)) * ((900 / 3601 : ℝ) * degU v) =
          30 ^ 2 * ((d : ℝ) * degU v) := by ring
      rw [hmul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    linarith
  have hsum_w_amgm : ∀ v : P → ℤˣ, ∑ p ∈ inducedCubeDirs U v, w v p ≤
      a v + (900 / 3601 : ℝ) * degU v := fun v ↦ by
    have h1 := hsum_w v
    have h2 := hamgm v
    dsimp only [a]
    linarith
  let φ : (P → ℤˣ) → P → ℝ := fun v p ↦ w v p / √(a v)
  let ψ : (P → ℤˣ) → P → ℝ := fun v _ ↦ 1 / √(a v)
  let δ : ℝ := 1 / (7202 * (d : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hpt_edge : ∀ v : P → ℤˣ, ∀ p : P,
      ψ v p + ψ (cubeFlip v p) p ≤ (2 + δ) * (φ v p + φ (cubeFlip v p) p) := fun v p ↦ by
    have hlip : |a v - a (cubeFlip v p)| ≤ 1 := by
      have hadj : (SimpleGraph.hammingGraph P ℤˣ).Adj v (cubeFlip v p) :=
        hammingGraph_adj_cubeFlip v p
      have hsub : a v - a (cubeFlip v p) = ρ v - ρ (cubeFlip v p) := by
        dsimp only [a]; ring
      rw [hsub]
      exact cubeDist_abs_sub_le_one_of_adj ℱ hℱ hadj
    have hr : |1 / √(a v) - 1 / √(a (cubeFlip v p))| ≤
        δ * min (1 / √(a v)) (1 / √(a (cubeFlip v p))) := by
      simpa only [δ, show 2 * (3601 * (d : ℝ)) = 7202 * (d : ℝ) by ring] using
        abs_inv_sqrt_sub_le hc_pos (ha_ge v) (ha_ge (cubeFlip v p)) hlip
    have hw₁ : 0 ≤ w v p := fracOrientationWeight_nonneg ℱ hℱ v p
    have hw₂ : 0 ≤ w (cubeFlip v p) p := fracOrientationWeight_nonneg ℱ hℱ (cubeFlip v p) p
    have hw : w v p + w (cubeFlip v p) p = 1 := fracOrientationWeight_add_cubeFlip ℱ hℱ v p
    simpa only [φ, ψ, div_eq_mul_inv, one_mul] using weighted_add_recip_le hw₁ hw₂ hw hr hδ0
  have hdouble_edge :
      ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, ψ v p ≤
        (2 + δ) * ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p := by
    have h1 := two_mul_sum_inducedCubeDirs U ψ
    have h2 := two_mul_sum_inducedCubeDirs U φ
    have hsum_le :
        ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, (ψ v p + ψ (cubeFlip v p) p) ≤
          ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, (2 + δ) * (φ v p + φ (cubeFlip v p) p) :=
      Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun p _ ↦ hpt_edge v p
    simp_rw [← Finset.mul_sum] at hsum_le
    rw [← h1, ← h2] at hsum_le
    linarith
  let S₁ : ℝ := ∑ v ∈ U, degU v / √(a v)
  let S₂ : ℝ := ∑ v ∈ U, √(a v)
  have hS₁_eq : ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, ψ v p = S₁ := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [ψ, degU, div_eq_mul_inv]
  have hφ_le : ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p ≤
      S₂ + (900 / 3601 : ℝ) * S₁ := by
    calc
      ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p
          = ∑ v ∈ U, (∑ p ∈ inducedCubeDirs U v, w v p) / √(a v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_div]
      _ ≤ ∑ v ∈ U, (a v + (900 / 3601 : ℝ) * degU v) / √(a v) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact div_le_div_of_nonneg_right (hsum_w_amgm v) (hsa_pos v).le
      _ = ∑ v ∈ U, (√(a v) + (900 / 3601 : ℝ) * (degU v / √(a v))) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hsq : a v / √(a v) = √(a v) := by
          rw [div_eq_iff (hsa_pos v).ne', Real.mul_self_sqrt (ha_pos v).le]
        rw [add_div, hsq]
        ring
      _ = S₂ + (900 / 3601 : ℝ) * S₁ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hS₁_bound : S₁ ≤ (2 + δ) * (S₂ + (900 / 3601 : ℝ) * S₁) := by
    have h2pos : (0 : ℝ) ≤ 2 + δ := by positivity
    calc
      S₁ = ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, ψ v p := hS₁_eq.symm
      _ ≤ (2 + δ) * ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, φ v p := hdouble_edge
      _ ≤ (2 + δ) * (S₂ + (900 / 3601 : ℝ) * S₁) := mul_le_mul_of_nonneg_left hφ_le h2pos
  have hδ_le : δ ≤ 1 / 7202 := by
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc_pos' : 0 < 1 - (900 / 3601 : ℝ) * (2 + δ) := by nlinarith
  have hc_lt : 2 + δ < 4 * (1 - (900 / 3601 : ℝ) * (2 + δ)) := by nlinarith
  have hS₂_nonneg : 0 ≤ S₂ := Finset.sum_nonneg fun v _ ↦ (hsa_pos v).le
  have hS₁_le_4S₂ : S₁ ≤ 4 * S₂ := by
    have hmul : (1 - (900 / 3601 : ℝ) * (2 + δ)) * S₁ ≤
        (1 - (900 / 3601 : ℝ) * (2 + δ)) * (4 * S₂) := by
      have h1 : (1 - (900 / 3601 : ℝ) * (2 + δ)) * S₁ ≤ (2 + δ) * S₂ := by linarith
      have h2 : (2 + δ) * S₂ ≤ 4 * (1 - (900 / 3601 : ℝ) * (2 + δ)) * S₂ :=
        mul_le_mul_of_nonneg_right hc_lt.le hS₂_nonneg
      linarith
    exact le_of_mul_le_mul_left hmul hc_pos'
  have hcs : ∑ v ∈ U, √(degU v) ≤ 2 * S₂ := by
    let f : (P → ℤˣ) → ℝ := fun v ↦ √(degU v / √(a v))
    let g : (P → ℤˣ) → ℝ := fun v ↦ √(√(a v))
    have hfg : ∑ v ∈ U, f v * g v = ∑ v ∈ U, √(degU v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [f, g]
      rw [← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (hsa_pos v).le),
        div_mul_cancel₀ _ (hsa_pos v).ne']
    have hf2 : ∑ v ∈ U, f v ^ 2 = S₁ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (hsa_pos v).le)
    have hg2 : ∑ v ∈ U, g v ^ 2 = S₂ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact Real.sq_sqrt (hsa_pos v).le
    have hmul_sq := Finset.sum_mul_sq_le_sq_mul_sq U f g
    rw [hfg, hf2, hg2] at hmul_sq
    have hsq_le : (∑ v ∈ U, √(degU v)) ^ 2 ≤ (2 * S₂) ^ 2 := by
      calc
        (∑ v ∈ U, √(degU v)) ^ 2 ≤ S₁ * S₂ := hmul_sq
        _ ≤ (4 * S₂) * S₂ := mul_le_mul_of_nonneg_right hS₁_le_4S₂ hS₂_nonneg
        _ = (2 * S₂) ^ 2 := by ring
    nlinarith [Finset.sum_nonneg (fun v (_ : v ∈ U) ↦ Real.sqrt_nonneg (degU v)), hS₂_nonneg]
  have hedges_real :
      (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ) ≤
        ∑ v ∈ U, (ρ v + 120 * √((d : ℝ) * a v)) := by
    calc
      (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ)
          = ∑ v ∈ U, ∑ p ∈ inducedCubeDirs U v, w v p :=
        card_inducedCubeEdges_eq_sum_fracOrientationWeight ℱ hℱ U
      _ ≤ ∑ v ∈ U, (ρ v + 60 * √((d : ℝ) * degU v)) :=
        Finset.sum_le_sum fun v _ ↦ hsum_w v
      _ = (∑ v ∈ U, ρ v) + 60 * √(d : ℝ) * (∑ v ∈ U, √(degU v)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Real.sqrt_mul hd_pos.le]
        ring
      _ ≤ (∑ v ∈ U, ρ v) + 60 * √(d : ℝ) * (2 * S₂) := by gcongr
      _ = ∑ v ∈ U, (ρ v + 120 * √((d : ℝ) * a v)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        dsimp only [S₂]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Real.sqrt_mul hd_pos.le]
        ring
  have hceil_real :
      (((SimpleGraph.hammingGraph P ℤˣ).induce (U : Set (P → ℤˣ))).edgeFinset.card : ℝ) ≤
        ((∑ v ∈ U, Nat.ceil ((cubeDist ℱ hℱ v : ℝ) +
          120 * √((d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d))) : ℕ) : ℝ) := by
    refine hedges_real.trans ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hcast_eq : (d : ℝ) * a v = ((d * (cubeDist ℱ hℱ v + 3601 * d) : ℕ) : ℝ) := by
      dsimp only [a, ρ]
      push_cast
      ring
    rw [hcast_eq]
    exact (Nat.le_ceil _).trans_eq' (by dsimp only [ρ])
  exact_mod_cast hceil_real

/-- **Existence of an orientation of the Boolean cube with bounded outdegree**: under `1 ≤ d`,
`hℱ : ℱ.Nonempty`, and `HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d`, there exists an orientation `D`
of `SimpleGraph.hammingGraph P ℤˣ` satisfying `D.outDegree v ≤ cubeDist ℱ hℱ v + 120 * √(d *
cubeDist ℱ hℱ v) + 7202 * d` for every vertex `v : P → ℤˣ`. -/
theorem exists_cubeOrientation_outDegree_le {P : Type*} [Fintype P] [DecidableEq P]
    {d : ℕ} (hd : 1 ≤ d) {ℱ : Finset (P → ℤˣ)} (hℱ : ℱ.Nonempty)
    (hvc : HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d) :
    ∃ D : Digraph (P → ℤˣ), D.IsOrientationOf (SimpleGraph.hammingGraph P ℤˣ) ∧
      ∀ v : P → ℤˣ, (D.outDegree v : ℝ) ≤
        (cubeDist ℱ hℱ v : ℝ) + 120 * √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ)) + 7202 * d := by
  let b : (P → ℤˣ) → ℕ := fun v ↦
    Nat.ceil ((cubeDist ℱ hℱ v : ℝ) + 120 * √((d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d)))
  obtain ⟨D, hD, hDb⟩ :=
    (exists_isOrientationOf_outDegree_le_iff (SimpleGraph.hammingGraph P ℤˣ) b).mpr
      (fun U ↦ card_inducedCubeEdges_le_sum_ceil hd hℱ hvc U)
  refine ⟨D, hD, fun v ↦ ?_⟩
  have hcast : (D.outDegree v : ℝ) ≤ (b v : ℝ) := Nat.cast_le.mpr (hDb v)
  have hceil : (b v : ℝ) < (cubeDist ℱ hℱ v : ℝ) +
      120 * √((d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d)) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsqrt_split :
      √((d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d)) ≤
        √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ)) + √3601 * d := by
    have hadd : (d : ℝ) * ((cubeDist ℱ hℱ v : ℝ) + 3601 * d) =
        (d : ℝ) * (cubeDist ℱ hℱ v : ℝ) + 3601 * (d : ℝ) ^ 2 := by ring
    rw [hadd]
    calc
      √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ) + 3601 * (d : ℝ) ^ 2)
          ≤ √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ)) + √(3601 * (d : ℝ) ^ 2) :=
        sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
      _ = √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ)) + √3601 * d := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3601), Real.sqrt_sq (Nat.cast_nonneg d)]
  have hsqrt3601 : 120 * √3601 < 7201 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3601), Real.sqrt_nonneg 3601]
  have hd_one : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmul_d : 120 * √3601 * (d : ℝ) ≤ 7201 * (d : ℝ) :=
    mul_le_mul_of_nonneg_right hsqrt3601.le (Nat.cast_nonneg d)
  linarith

/-- Canonical deterministic orientation of the Boolean cube `SimpleGraph.hammingGraph P ℤˣ`
associated to VC dimension bound `d` and nonempty finite trace `ℱ`. -/
def cubeOrientation {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) : Digraph (P → ℤˣ) :=
  @dite _ (1 ≤ d ∧ ℱ.Nonempty ∧ HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d)
    (Classical.propDecidable _)
    (fun h ↦ (exists_cubeOrientation_outDegree_le h.1 h.2.1 h.2.2).choose)
    (fun _ ↦ (SimpleGraph.hammingGraph P ℤˣ).exists_isOrientationOf.choose)

/-- Definitional expansion of `cubeOrientation`. -/
lemma cubeOrientation_def {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) :
    cubeOrientation d ℱ =
      @dite _ (1 ≤ d ∧ ℱ.Nonempty ∧ HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d)
        (Classical.propDecidable _)
        (fun h ↦ (exists_cubeOrientation_outDegree_le h.1 h.2.1 h.2.2).choose)
        (fun _ ↦ (SimpleGraph.hammingGraph P ℤˣ).exists_isOrientationOf.choose) := by rfl

/-- `cubeOrientation d ℱ` is always an orientation of `SimpleGraph.hammingGraph P ℤˣ`. -/
theorem isOrientationOf_cubeOrientation {P : Type*} [Fintype P] [DecidableEq P]
    (d : ℕ) (ℱ : Finset (P → ℤˣ)) :
    (cubeOrientation d ℱ).IsOrientationOf (SimpleGraph.hammingGraph P ℤˣ) := by
  classical
  rw [cubeOrientation_def]
  split_ifs with h
  · exact (exists_cubeOrientation_outDegree_le h.1 h.2.1 h.2.2).choose_spec.1
  · exact (SimpleGraph.hammingGraph P ℤˣ).exists_isOrientationOf.choose_spec

/-- **Cube orientation outdegree bound (`\eqref{eq:orientation-main}`)**: under `1 ≤ d`,
`hℱ : ℱ.Nonempty`, and `HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d`, every vertex `v` satisfies
`out(v; σ) ≤ ρ_ℱ(v) + 120 * √(d * ρ_ℱ(v)) + 7202 * d`. -/
theorem outDegree_cubeOrientation_le {P : Type*} [Fintype P] [DecidableEq P]
    {d : ℕ} (hd : 1 ≤ d) {ℱ : Finset (P → ℤˣ)} (hℱ : ℱ.Nonempty)
    (hvc : HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d) (v : P → ℤˣ) :
    ((cubeOrientation d ℱ).outDegree v : ℝ) ≤
      (cubeDist ℱ hℱ v : ℝ) + 120 * √((d : ℝ) * (cubeDist ℱ hℱ v : ℝ)) + 7202 * d := by
  classical
  rw [cubeOrientation_def]
  split_ifs with h
  · exact (exists_cubeOrientation_outDegree_le hd hℱ hvc).choose_spec.2 v
  · exact absurd ⟨hd, hℱ, hvc⟩ h

end CubeOrientation

/-! ### 3. Leave-One-Out Edge Prediction Rule and Empirical Risk Bound -/

section LeaveOneOut

/-- Leave-one-out binary prediction rule (`\Cref{alg:loo}`) induced by a cube orientation `D`:
for held-out coordinate `i` and observed labels `(y j)_{j ≠ i}`, it predicts the `i`-th coordinate
of the head of the edge `{y[i ↦ -1], y[i ↦ 1]}` in `D`. -/
def looPredict {P : Type*} [DecidableEq P] (D : Digraph (P → ℤˣ)) (i : P)
    (y : P → ℤˣ) : ℤˣ :=
  @ite ℤˣ (D.Adj (Function.update y i (-1)) (Function.update y i 1))
    (Classical.propDecidable _) 1 (-1)

/-- Definitional expansion of `looPredict`. -/
lemma looPredict_def {P : Type*} [DecidableEq P] (D : Digraph (P → ℤˣ)) (i : P)
    (y : P → ℤˣ) :
    looPredict D i y =
      @ite ℤˣ (D.Adj (Function.update y i (-1)) (Function.update y i 1))
        (Classical.propDecidable _) 1 (-1) := by rfl

/-- Updating the held-out coordinate `i` leaves `looPredict D i y` unchanged, showing that the
prediction depends only on the remaining coordinates `(y j)_{j ≠ i}`. -/
@[simp]
theorem looPredict_update {P : Type*} [DecidableEq P] (D : Digraph (P → ℤˣ)) (i : P)
    (y : P → ℤˣ) (b : ℤˣ) :
    looPredict D i (Function.update y i b) = looPredict D i y := by
  classical
  simp only [looPredict_def, Function.update_idem]

/-- Agreement of `y` and `y'` off coordinate `i` implies `looPredict D i y = looPredict D i y'`. -/
theorem looPredict_congr_ne {P : Type*} [DecidableEq P] (D : Digraph (P → ℤˣ)) (i : P)
    {y y' : P → ℤˣ} (hy : ∀ j, j ≠ i → y j = y' j) :
    looPredict D i y = looPredict D i y' := by
  have h1 : Function.update y i (-1) = Function.update y' i (-1) := by
    ext j; by_cases hj : j = i <;> simp [hj, hy]
  have h2 : Function.update y i 1 = Function.update y' i 1 := by
    ext j; by_cases hj : j = i <;> simp [hj, hy]
  classical
  simp only [looPredict_def, h1, h2]

/-- In an orientation `D` of `SimpleGraph.hammingGraph P ℤˣ`, `looPredict D i y` errs on `y i`
if and only if `D` has an outgoing arc from `y` to `cubeFlip y i`. -/
theorem looPredict_ne_iff_adj {P : Type*} [DecidableEq P] {D : Digraph (P → ℤˣ)}
    (hD : D.IsOrientationOf (SimpleGraph.hammingGraph P ℤˣ)) (i : P) (y : P → ℤˣ) :
    looPredict D i y ≠ y i ↔ D.Adj y (cubeFlip y i) := by
  classical
  rw [looPredict_def]
  have hadj : (SimpleGraph.hammingGraph P ℤˣ).Adj y (cubeFlip y i) :=
    hammingGraph_adj_cubeFlip y i
  have hor : D.Adj y (cubeFlip y i) ∨ D.Adj (cubeFlip y i) y := hD.adj_or_adj_of_adj hadj
  have hanti : ¬ (D.Adj y (cubeFlip y i) ∧ D.Adj (cubeFlip y i) y) :=
    fun h ↦ hD.isOriented.not_adj_symm h.1 h.2
  rcases Int.units_eq_one_or (y i) with hy | hy
  · have hpos : Function.update y i 1 = y := Function.update_eq_self_iff.mpr hy.symm
    have hneg : Function.update y i (-1) = cubeFlip y i := by
      rw [cubeFlip_def, hy]
    rw [hpos, hneg, hy]
    split_ifs with h
    · constructor
      · intro hne; exact absurd rfl hne
      · intro hadj'; exact absurd ⟨hadj', h⟩ hanti
    · constructor
      · intro _; exact hor.resolve_right h
      · intro _; decide
  · have hneg : Function.update y i (-1) = y := Function.update_eq_self_iff.mpr hy.symm
    have hpos : Function.update y i 1 = cubeFlip y i := by
      rw [cubeFlip_def, hy, neg_neg]
    rw [hpos, hneg, hy]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ by decide⟩
    · exact ⟨fun hne ↦ absurd rfl hne, fun hadj' ↦ absurd hadj' h⟩

/-- The total number of leave-one-out errors of `looPredict D` on `y : P → ℤˣ` equals the
outdegree `D.outDegree y`. -/
theorem card_filter_looPredict_ne_eq_outDegree {P : Type*} [Fintype P] [DecidableEq P]
    {D : Digraph (P → ℤˣ)} (hD : D.IsOrientationOf (SimpleGraph.hammingGraph P ℤˣ))
    (y : P → ℤˣ) :
    #(Finset.univ.filter fun i : P ↦ looPredict D i y ≠ y i) = D.outDegree y := by
  classical
  rw [D.outDegree_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ cubeFlip y i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, (looPredict_ne_iff_adj hD i y).mp hi.2⟩
  · intro i₁ _ i₂ _ heq
    exact cubeFlip_right_injective y heq
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨i, rfl⟩ := hammingGraph_adj_iff_exists_cubeFlip.mp (hD.adj_of_adj hw.2)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (looPredict_ne_iff_adj hD i y).mpr hw.2⟩,
      rfl⟩

/-- Canonical leave-one-out predictor `cubeLooPred d ℱ i y` induced by `cubeOrientation d ℱ`. -/
def cubeLooPred {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (i : P) (y : P → ℤˣ) : ℤˣ :=
  looPredict (cubeOrientation d ℱ) i y

/-- Definitional expansion of `cubeLooPred`. -/
lemma cubeLooPred_def {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (i : P) (y : P → ℤˣ) :
    cubeLooPred d ℱ i y = looPredict (cubeOrientation d ℱ) i y := by rfl

/-- Updating the held-out coordinate `i` leaves `cubeLooPred d ℱ i y` unchanged. -/
@[simp]
theorem cubeLooPred_update {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (i : P) (y : P → ℤˣ) (b : ℤˣ) :
    cubeLooPred d ℱ i (Function.update y i b) = cubeLooPred d ℱ i y := by
  rw [cubeLooPred_def, cubeLooPred_def, looPredict_update]

/-- Agreement of `y` and `y'` off coordinate `i` implies `cubeLooPred d ℱ i y =
cubeLooPred d ℱ i y'`. -/
theorem cubeLooPred_congr_ne {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (i : P) {y y' : P → ℤˣ} (hy : ∀ j, j ≠ i → y j = y' j) :
    cubeLooPred d ℱ i y = cubeLooPred d ℱ i y' := by
  rw [cubeLooPred_def, cubeLooPred_def]
  exact looPredict_congr_ne (cubeOrientation d ℱ) i hy

/-- Leave-one-out empirical risk of `cubeLooPred d ℱ` on label vector `y : P → ℤˣ`. -/
def cubeLooEmpRisk {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (y : P → ℤˣ) : ℝ :=
  (Fintype.card P : ℝ)⁻¹ *
    (#(Finset.univ.filter fun i : P ↦ cubeLooPred d ℱ i y ≠ y i) : ℝ)

/-- Definitional expansion of `cubeLooEmpRisk`. -/
lemma cubeLooEmpRisk_def {P : Type*} [Fintype P] [DecidableEq P] (d : ℕ)
    (ℱ : Finset (P → ℤˣ)) (y : P → ℤˣ) :
    cubeLooEmpRisk d ℱ y = (Fintype.card P : ℝ)⁻¹ *
      (#(Finset.univ.filter fun i : P ↦ cubeLooPred d ℱ i y ≠ y i) : ℝ) := by rfl

/-- `cubeLooEmpRisk d ℱ y` equals `(Fintype.card P : ℝ)⁻¹ * (cubeOrientation d ℱ).outDegree y`. -/
theorem cubeLooEmpRisk_eq_inv_card_mul_outDegree {P : Type*} [Fintype P] [DecidableEq P]
    (d : ℕ) (ℱ : Finset (P → ℤˣ)) (y : P → ℤˣ) :
    cubeLooEmpRisk d ℱ y =
      (Fintype.card P : ℝ)⁻¹ * ((cubeOrientation d ℱ).outDegree y : ℝ) := by
  rw [cubeLooEmpRisk_def]
  simp_rw [cubeLooPred_def]
  rw [card_filter_looPredict_ne_eq_outDegree (isOrientationOf_cubeOrientation d ℱ) y]

/-- **Leave-one-out empirical risk bound (`\eqref{eq:loo-main}`)**: for `n ≥ 1`, nonempty binary
class `ℋ` with `HasBinaryVCDimLe ℋ d` (`1 ≤ d`), and any labeled sample `S : Fin n → 𝒳 × ℤˣ`,
the deterministic leave-one-out predictor `cubeLooPred d (traceClass ℋ (fun j ↦ (S j).1))`
achieves empirical error at most `empMinBinaryRisk ℋ S + 120 * √(d * empMinBinaryRisk ℋ S / n)
+ 7202 * d / n`. -/
theorem looEmpRisk_traceClass_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hvc : HasBinaryVCDimLe ℋ d)
    (S : Fin n → 𝒳 × ℤˣ) :
    ((n : ℝ)⁻¹ * (#(Finset.univ.filter fun i : Fin n ↦
        cubeLooPred d (traceClass ℋ fun j ↦ (S j).1) i (fun j ↦ (S j).2) ≠ (S i).2) : ℝ)) ≤
      empMinBinaryRisk ℋ S + 120 * √((d : ℝ) * empMinBinaryRisk ℋ S / n) +
        7202 * (d : ℝ) / n := by
  let x : Fin n → 𝒳 := fun j ↦ (S j).1
  let y : Fin n → ℤˣ := fun j ↦ (S j).2
  let ℱ : Finset (Fin n → ℤˣ) := traceClass ℋ x
  have hℱ : ℱ.Nonempty := (traceClass_nonempty_iff x).mpr hℋ
  have hvc_tr : HasBinaryVCDimLe (ℱ : Set (Fin n → ℤˣ)) d := hasBinaryVCDimLe_traceClass hvc x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlhs : ((n : ℝ)⁻¹ * (#(Finset.univ.filter fun i : Fin n ↦
        cubeLooPred d ℱ i y ≠ y i) : ℝ)) =
      (n : ℝ)⁻¹ * ((cubeOrientation d ℱ).outDegree y : ℝ) := by
    have hcard : #(Finset.univ.filter fun i : Fin n ↦ cubeLooPred d ℱ i y ≠ y i) =
        (cubeOrientation d ℱ).outDegree y := by
      simp_rw [cubeLooPred_def]
      exact card_filter_looPredict_ne_eq_outDegree (isOrientationOf_cubeOrientation d ℱ) y
    rw [hcard]
  have hdist_eq : (cubeDist ℱ hℱ y : ℝ) = (n : ℝ) * empMinBinaryRisk ℋ S := by
    have hinf := empMinBinaryRisk_eq_traceClass_inf hℋ S
    have hdist_inf : cubeDist ℱ hℱ y = ℱ.inf' hℱ fun v ↦
        (Finset.univ.filter fun i : Fin n ↦ v i ≠ y i).card := by
      rw [cubeDist_def]
      refine congrArg (ℱ.inf' hℱ) (funext fun v ↦ ?_)
      rw [hammingDist]
      congr 1; ext i; simp [ne_comm]
    rw [← hdist_inf] at hinf
    rw [hinf]
    field_simp [hn_pos.ne']
  have hbound := outDegree_cubeOrientation_le hd hℱ hvc_tr y
  have hscaled : (n : ℝ)⁻¹ * ((cubeOrientation d ℱ).outDegree y : ℝ) ≤
      (n : ℝ)⁻¹ * ((cubeDist ℱ hℱ y : ℝ) +
        120 * √((d : ℝ) * (cubeDist ℱ hℱ y : ℝ)) + 7202 * d) :=
    mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hn_pos.le)
  have hsqrt_scale : (n : ℝ)⁻¹ * √((d : ℝ) * ((n : ℝ) * empMinBinaryRisk ℋ S)) =
      √((d : ℝ) * empMinBinaryRisk ℋ S / n) := by
    have hinv_sqrt : (n : ℝ)⁻¹ = √(((n : ℝ)⁻¹) ^ 2) :=
      (Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)).symm
    conv_lhs => rw [hinv_sqrt, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp [hn_pos.ne']
  rw [hlhs]
  refine hscaled.trans_eq ?_
  rw [hdist_eq, mul_add, mul_add]
  have ht1 : (n : ℝ)⁻¹ * ((n : ℝ) * empMinBinaryRisk ℋ S) = empMinBinaryRisk ℋ S := by
    field_simp [hn_pos.ne']
  have ht2 : (n : ℝ)⁻¹ * (120 * √((d : ℝ) * ((n : ℝ) * empMinBinaryRisk ℋ S))) =
      120 * √((d : ℝ) * empMinBinaryRisk ℋ S / n) := by
    rw [← hsqrt_scale]; ring
  have ht3 : (n : ℝ)⁻¹ * (7202 * (d : ℝ)) = 7202 * (d : ℝ) / n := by ring
  rw [ht1, ht2, ht3]

/-- Version of `looEmpRisk_traceClass_le` stated in terms of `cubeLooEmpRisk`. -/
theorem cubeLooEmpRisk_traceClass_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hvc : HasBinaryVCDimLe ℋ d)
    (S : Fin n → 𝒳 × ℤˣ) :
    cubeLooEmpRisk d (traceClass ℋ fun j ↦ (S j).1) (fun j ↦ (S j).2) ≤
      empMinBinaryRisk ℋ S + 120 * √((d : ℝ) * empMinBinaryRisk ℋ S / n) +
        7202 * (d : ℝ) / n := by
  rw [cubeLooEmpRisk_def, Fintype.card_fin]
  exact looEmpRisk_traceClass_le hℋ hd hn hvc S

end LeaveOneOut

end

end Papers.arxiv_2608_06363
