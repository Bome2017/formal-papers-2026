module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wang, Nathan Lannan, "All parallel
   chip-firing games with $2|E|-|V|<|\sigma|<2|E|$ have period $2$", arXiv:2608.04153,
   https://arxiv.org/abs/2608.04153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.Parallel.Defs
public import Papers.arxiv_2608_04153.WaitingRound

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Chip-Count Density Bounds and Tightness Configurations

This module formalizes the edge-charge summation bound, low-density and high-density chip-count
bounds, and tightness examples for parallel chip-firing games on a finite connected simple graph
`G : SimpleGraph V`:

1. **Edge-charge summation bound**: grouping directed dart differences
   by `SimpleGraph.Dart.fst` and `SimpleGraph.Dart.edge` yields the edge-charge summation
   identity `sum_neighborFinset_chipCumFire_sub_eq_sum_sym2EdgeCharge`, and evaluating the
   telescoped Laplacian identity at waiting rounds proves `chipCount_le_add_sum_sym2EdgeCharge`.
2. **Low-density bound**: any configuration with activity `< 1 / 2`
   satisfies `(chipCount σ : ℤ) ≤ 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)`
   (`chipCount_le_of_chipActivity_lt_half`).
3. **High-density bound**: any configuration with activity `> 1 / 2`
   satisfies `2 * G.edgeFinset.card ≤ chipCount σ`
   (`two_mul_edges_le_chipCount_of_half_lt_chipActivity`).
4. **Tightness configurations**: on connected graphs with at least two vertices,
   `lowTightConfig G v = G.degree v - 1` has `2 * |E| - |V|` chips and activity `0`, while
   `highTightConfig G v = G.degree v` has `2 * |E|` chips and activity `1`.
-/

public section

namespace Papers.arxiv_2608_04153

open SimpleGraph

/-! ### Edge-Charge Summation Bound -/

section EdgeSummation

variable {V : Type*} [Fintype V]

private lemma sum_dart_eq_sum_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → V → ℤ) :
    ∑ d : G.Dart, g d.fst d.snd = ∑ v : V, ∑ w ∈ G.neighborFinset v, g v w := by
  have := Classical.decEq V
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
    (t := (Finset.univ : Finset V)) (g := fun d : G.Dart ↦ d.fst)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.fst = v) =
      Finset.univ.image (G.dartOfNeighborSet v) := by
    convert G.dart_fst_fiber v
  rw [hfib, Finset.sum_image (fun x _ y _ h ↦ G.dartOfNeighborSet_injective v h)]
  change ∑ w : G.neighborSet v, g v w.1 = ∑ w ∈ G.neighborFinset v, g v w
  rw [← Finset.sum_coe_sort (G.neighborFinset v)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by simp) _ _ fun _ ↦ rfl

private lemma sum_dart_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : V → V → ℤ) :
    ∑ d : G.Dart, g d.fst d.snd =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun v w ↦ g v w + g w v, fun _ _ ↦ add_comm _ _⟩ e := by
  have := Classical.decEq V
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
    (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ v w =>
    have hadj : G.Adj v w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
    let d₀ : G.Dart := ⟨(v, w), hadj⟩
    have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(v, w)) = {d₀, d₀.symm} := by
      convert SimpleGraph.Dart.edge_fiber d₀
      rfl
    rw [hfib, Finset.sum_pair d₀.symm_ne.symm, Sym2.lift_mk]
    rfl

/-- Grouping vertex-neighbor cumulative firing differences over all directed darts pairs opposite
orientations on each edge into `sym2EdgeCharge`. -/
theorem sum_neighborFinset_chipCumFire_sub_eq_sum_sym2EdgeCharge (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ τ : V → ℕ) :
    ∑ v : V, ∑ w ∈ G.neighborFinset v,
        ((G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)) =
      ∑ e ∈ G.edgeFinset, sym2EdgeCharge G σ τ e := by
  let g : V → V → ℤ := fun v w ↦
    (G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)
  calc
    ∑ v : V, ∑ w ∈ G.neighborFinset v, g v w
      = ∑ d : G.Dart, g d.fst d.snd := (sum_dart_eq_sum_neighborFinset G g).symm
    _ = ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun v w ↦ g v w + g w v, fun _ _ ↦ add_comm _ _⟩ e :=
        sum_dart_eq_sum_edgeFinset G g
    _ = ∑ e ∈ G.edgeFinset, sym2EdgeCharge G σ τ e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ v w =>
          rw [Sym2.lift_mk, sym2EdgeCharge_mk, edgeCharge_def]

/-- Summation bound in terms of `sym2EdgeCharge` for any choice of vertex waiting rounds `τ` at
which each vertex `v` does not fire. -/
theorem chipCount_le_add_sum_sym2EdgeCharge_of_wait {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ τ : V → ℕ} (hwait : ∀ v, G.chipFireInd (G.chipStep^[τ v] σ) v = 0) :
    (chipCount σ : ℤ) ≤
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) +
        ∑ e ∈ G.edgeFinset, sym2EdgeCharge G σ τ e := by
  have hpt : ∀ v : V,
      (σ v : ℤ) ≤ (G.degree v : ℤ) - 1 +
        ∑ w ∈ G.neighborFinset v,
          ((G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)) := by
    intro v
    have hlt : G.chipStep^[τ v] σ v < G.degree v := (G.chipFireInd_eq_zero_iff _ v).mp (hwait v)
    have htel := G.natCast_chipStep_iterate_eq_sub_sum σ (τ v) v
    omega
  have hsum :
      (chipCount σ : ℤ) ≤
        ∑ v : V, ((G.degree v : ℤ) - 1) +
          ∑ v : V, ∑ w ∈ G.neighborFinset v,
            ((G.chipCumFire σ (τ v) v : ℤ) - (G.chipCumFire σ (τ v) w : ℤ)) := by
    rw [chipCount_def, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ hpt v
  have hdeg : (∑ v : V, ((G.degree v : ℤ) - 1)) =
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have htwo : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [htwo]
  rw [hdeg, sum_neighborFinset_chipCumFire_sub_eq_sum_sym2EdgeCharge] at hsum
  exact hsum

/-- Summation bound at the selected waiting rounds `waitingRound`: for any
periodic configuration `σ` on a connected graph `G` with activity `< 1`, `chipCount σ` is at most
`2 * |E| - |V|` plus the total edge charge. -/
theorem chipCount_le_add_sum_sym2EdgeCharge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (ha : G.chipActivity σ < 1) :
    (chipCount σ : ℤ) ≤
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) +
        ∑ e ∈ G.edgeFinset, sym2EdgeCharge G σ (waitingRound hG hper ha) e :=
  chipCount_le_add_sum_sym2EdgeCharge_of_wait (chipFireInd_waitingRound_eq_zero hG hper ha)

end EdgeSummation

/-! ### Low-Density Bound -/

section LowDensity

variable {V : Type*} [Fintype V]

/-- Low-density chip-count bound for periodic configurations with activity `< 1 / 2`. -/
theorem IsChipPeriodic.chipCount_le_of_chipActivity_lt_half {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {σ : V → ℕ} (hper : G.IsChipPeriodic σ)
    (ha : G.chipActivity σ < 1 / 2) :
    (chipCount σ : ℤ) ≤ 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
  have ha1 : G.chipActivity σ < 1 := lt_trans ha (by norm_num)
  have hsum := chipCount_le_add_sum_sym2EdgeCharge hG hper ha1
  have hcharge :
      ∑ e ∈ G.edgeFinset, sym2EdgeCharge G σ (waitingRound hG hper ha1) e ≤ 0 :=
    Finset.sum_nonpos fun e _ ↦
      sym2EdgeCharge_waitingRound_nonpos_of_chipActivity_lt_half hG hper ha e
  linarith

/-- Low-density bound: on a connected graph `G`, any initial chip
configuration `σ` with firing activity `< 1 / 2` satisfies
`(chipCount σ : ℤ) ≤ 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)`. -/
theorem chipCount_le_of_chipActivity_lt_half {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ} (ha : G.chipActivity σ < 1 / 2) :
    (chipCount σ : ℤ) ≤ 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
  let τ := G.chipStep^[G.chipPreperiod σ] σ
  have hper : G.IsChipPeriodic τ := G.isChipPeriodic_chipStep_chipPreperiod σ
  have haτ : G.chipActivity τ < 1 / 2 := by
    rw [chipActivity_chipStep_iterate hG]
    exact ha
  have hle := IsChipPeriodic.chipCount_le_of_chipActivity_lt_half hG hper haτ
  rwa [G.chipCount_chipStep_iterate] at hle

end LowDensity

/-! ### High-Density Bound -/

section HighDensity

variable {V : Type*} [Fintype V]

/-- High-density bound: on a connected graph `G`, any initial chip
configuration `σ` with firing activity `> 1 / 2` satisfies
`2 * G.edgeFinset.card ≤ chipCount σ`. -/
theorem two_mul_edges_le_chipCount_of_half_lt_chipActivity {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {σ : V → ℕ} (ha : 1 / 2 < G.chipActivity σ) :
    2 * G.edgeFinset.card ≤ chipCount σ := by
  let τ := G.chipStep^[G.chipPreperiod σ] σ
  have hcount : chipCount τ = chipCount σ := G.chipCount_chipStep_iterate σ (G.chipPreperiod σ)
  have hperτ : G.IsChipPeriodic τ := G.isChipPeriodic_chipStep_chipPreperiod σ
  have haτ : 1 / 2 < G.chipActivity τ := by
    rw [chipActivity_chipStep_iterate hG]
    exact ha
  rcases (G.chipActivity_le_one τ).eq_or_lt with ha1 | halt
  · rw [← hcount, chipCount_def, ← G.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_le_sum fun v _ ↦ hperτ.degree_le_of_chipActivity_eq_one hG ha1 v
  · have hna : G.IsChipNonAbundant τ := hperτ.isChipNonAbundant_of_chipActivity_lt_one hG halt
    have hcomp_act : G.chipActivity (G.chipComplement τ) < 1 / 2 := by
      rw [hna.chipActivity_chipComplement hG]
      linarith
    have hcomp_le := chipCount_le_of_chipActivity_lt_half hG hcomp_act
    have hadd := hna.chipCount_chipComplement_add
    have hle : (2 * G.edgeFinset.card : ℤ) ≤ (chipCount τ : ℤ) := by linarith
    rw [← hcount]
    exact_mod_cast hle

end HighDensity

/-! ### Tightness Configurations -/

section Tightness

variable {V : Type*} [Fintype V]

/-- Low-density tightness configuration `σ(v) = G.degree v - 1`. -/
def lowTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  G.degree v - 1

/-- Unfolding equation for `lowTightConfig`. -/
theorem lowTightConfig_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    lowTightConfig G = fun v ↦ G.degree v - 1 := by
  rfl

/-- Evaluation of `lowTightConfig` at a vertex `v`. -/
@[simp, grind =]
theorem lowTightConfig_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    lowTightConfig G v = G.degree v - 1 := by
  rfl

/-- High-density tightness configuration `σ(v) = G.degree v`. -/
def highTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  G.degree v

/-- Unfolding equation for `highTightConfig`. -/
theorem highTightConfig_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    highTightConfig G = fun v ↦ G.degree v := by
  rfl

/-- Evaluation of `highTightConfig` at a vertex `v`. -/
@[simp, grind =]
theorem highTightConfig_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    highTightConfig G v = G.degree v := by
  rfl

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw.symm
  | cons hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset v _).mpr hadj⟩

/-- On a connected graph with at least two vertices, `lowTightConfig G` has total chip count
`2 * |E| - |V|`. -/
theorem chipCount_lowTightConfig {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    (chipCount (lowTightConfig G) : ℤ) =
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) := by
  rw [chipCount_def, Nat.cast_sum]
  have hpt : ∀ v : V, (lowTightConfig G v : ℤ) = (G.degree v : ℤ) - 1 := by
    intro v
    have hpos := degree_pos_of_connected hG hcard v
    rw [lowTightConfig_apply]
    omega
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  have hdeg : (∑ v : V, (G.degree v : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdeg]

/-- `lowTightConfig G` is a fixed point of `G.chipStep`. -/
theorem chipStep_lowTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chipStep (lowTightConfig G) = lowTightConfig G := by
  funext v
  rcases Nat.eq_zero_or_pos (G.degree v) with hd0 | hdpos
  · have hnb : G.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, G.card_neighborFinset_eq_degree, hd0]
    rw [G.chipStep_def, lowTightConfig_apply, hd0, hnb, Finset.sum_empty]
    simp
  · have hv : lowTightConfig G v < G.degree v := by
      rw [lowTightConfig_apply]
      omega
    rw [chipStep_of_lt_degree hv]
    have hsum : ∑ w ∈ G.neighborFinset v, G.chipFireInd (lowTightConfig G) w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      rw [G.chipFireInd_eq_zero_iff, lowTightConfig_apply]
      have hadj : G.Adj w v := ((G.mem_neighborFinset v w).mp hw).symm
      have hwpos : 0 < G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset w v).mpr hadj⟩
      omega
    rw [hsum, Nat.add_zero]

/-- `lowTightConfig G` has minimal period `1`. -/
theorem chipPeriod_lowTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chipPeriod (lowTightConfig G) = 1 := by
  have hle : G.chipPeriod (lowTightConfig G) ≤ 1 :=
    chipPeriod_le_of_eq zero_lt_one (t := 0) (by simpa using chipStep_lowTightConfig G)
  exact le_antisymm hle (G.chipPeriod_pos _)

/-- On a connected graph with at least two vertices, `lowTightConfig G` has activity `0`. -/
theorem chipActivity_lowTightConfig {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.chipActivity (lowTightConfig G) = 0 := by
  obtain ⟨v⟩ := hG.nonempty
  have hper : G.IsChipPeriodic (lowTightConfig G) := by
    rw [G.isChipPeriodic_iff, chipPeriod_lowTightConfig]
    simpa using chipStep_lowTightConfig G
  have hcf : G.chipCommonFire (lowTightConfig G) = 0 := by
    rw [← hper.chipCumFire_chipPeriod_eq hG v, chipPeriod_lowTightConfig, G.chipCumFire_succ,
      G.chipCumFire_zero, Nat.zero_add, Function.iterate_zero_apply, G.chipFireInd_eq_zero_iff,
      lowTightConfig_apply]
    have hpos := degree_pos_of_connected hG hcard v
    omega
  rw [G.chipActivity_def, hcf, Nat.cast_zero, zero_div]

/-- `highTightConfig G` has total chip count `2 * |E|`. -/
theorem chipCount_highTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] :
    chipCount (highTightConfig G) = 2 * G.edgeFinset.card := by
  simp only [chipCount_def, highTightConfig_apply, G.sum_degrees_eq_twice_card_edges]

/-- `highTightConfig G` is a fixed point of `G.chipStep`. -/
theorem chipStep_highTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chipStep (highTightConfig G) = highTightConfig G := by
  funext v
  have hv : G.degree v ≤ highTightConfig G v := by
    rw [highTightConfig_apply]
  rw [chipStep_of_degree_le hv]
  have hsum : ∑ w ∈ G.neighborFinset v, G.chipFireInd (highTightConfig G) w = G.degree v := by
    calc
      ∑ w ∈ G.neighborFinset v, G.chipFireInd (highTightConfig G) w
        = ∑ _w ∈ G.neighborFinset v, 1 :=
          Finset.sum_congr rfl fun w _ ↦ by rw [G.chipFireInd_eq_one_iff, highTightConfig_apply]
      _ = G.degree v := by simp [G.card_neighborFinset_eq_degree]
  rw [hsum, highTightConfig_apply, Nat.sub_self, Nat.zero_add]

/-- `highTightConfig G` has minimal period `1`. -/
theorem chipPeriod_highTightConfig (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.chipPeriod (highTightConfig G) = 1 := by
  have hle : G.chipPeriod (highTightConfig G) ≤ 1 :=
    chipPeriod_le_of_eq zero_lt_one (t := 0) (by simpa using chipStep_highTightConfig G)
  exact le_antisymm hle (G.chipPeriod_pos _)

/-- On a connected graph, `highTightConfig G` has activity `1`. -/
theorem chipActivity_highTightConfig {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.chipActivity (highTightConfig G) = 1 := by
  obtain ⟨v⟩ := hG.nonempty
  have hper : G.IsChipPeriodic (highTightConfig G) := by
    rw [G.isChipPeriodic_iff, chipPeriod_highTightConfig]
    simpa using chipStep_highTightConfig G
  have hcf : G.chipCommonFire (highTightConfig G) = 1 := by
    rw [← hper.chipCumFire_chipPeriod_eq hG v, chipPeriod_highTightConfig, G.chipCumFire_succ,
      G.chipCumFire_zero, Nat.zero_add, Function.iterate_zero_apply, G.chipFireInd_eq_one_iff,
      highTightConfig_apply]
  rw [G.chipActivity_def, hcf, chipPeriod_highTightConfig]
  norm_num

end Tightness

end Papers.arxiv_2608_04153
